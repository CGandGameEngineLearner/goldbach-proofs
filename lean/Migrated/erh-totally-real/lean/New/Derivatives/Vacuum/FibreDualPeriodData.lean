import New.Derivatives.Vacuum.HodgeDualEveryEmbedding
import New.Derivatives.Vacuum.FibrePeriodNormalised
import New.Derivatives.Vacuum.FibreActionDiagonal

/-!
# Diagonal period data of a member and its dual at every embedding

Let `A`, `A'` be group objects over `𝓞 K` with eigen-charts `zA`, `zA'` at the origin, and suppose
that at one embedding `σ₀` the complex fibres `A₀`, `A₀'` are a dual pair of complex tori
(uniformised by `ℂ^ι` with period lattices dual for the Hodge pairing, with projective
embeddings) on which the complex multiplications act diagonally with conjugate characters. Let
`σ = s ∘ σ₀` be another embedding, with complex fibres `DA`, `DA'`.

`exists_diagonal_dual_periodData`: there are uniformisations `vA` of `DA` and `wA'` of `DA'` such
that

* the period matrix of `zA` for `vA` is `1` and the period matrix of `zA'` for `wA'` is diagonal
  with non-zero entries;
* the period lattice of `wA'` is the Hodge dual of the period lattice of `vA`;
* `(vA, wA')` is the conjugate dual pair (`IsConjDualPair`).

The complex multiplications enter only through additive endomorphisms `α` of `A` and `α'` of `A'`
with diagonal tangent matrices `τ`, `τ'` in the charts, enough of them to separate any two
directions; the hypothesis `σ (τ' i) = conj (σ (τ i))` at the embedding `σ` holds for a CM field
because every embedding of a CM field commutes with complex conjugation. The only hypothesis at
`σ` on the fibres is one uniformisation of `DA` (it exists by
`IsProjEmbedding.nonempty_uniformisation`).

The proof: normalise a uniformisation of `DA` to period matrix `1`
(`exists_uniformisation_periodMatrix_one`), so that the endomorphisms are diagonal with entries
`σ (τ i)` (`lift_endo_eq_of_periodMatrix_one`); take the conjugate dual uniformisation
(`exists_conjDualPair`); by `hodgePeriodPairing_embedding_lift_adjoint` applied to an
endomorphism and its dual, the endomorphisms of `DA'` are diagonal with the conjugate entries;
hence the period matrix of the eigen-chart of `A'` is diagonal
(`periodMatrix_diagonal_of_endos`).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety
open ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory ComplexConjugate

namespace New.Arakelov

variable {K : Type} [Field K] [NumberField K] {A A' : Over (Spec (of (𝓞 K)))} [AddObj A]
  [AddObj A'] [ModuleObj ℤ A] [ModuleObj ℤ A'] {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
  {mA mA' : ℤ → Matrix ι ι (of K)} {σ₀ σ : K →+* ℂ}
  {A₀ A₀' DA DA' : Over (Spec (of ℂ))} [IsAbelianScheme A₀] [IsAbelianScheme A₀'] [AddObj DA]
  [IsAbelianScheme DA'] [ModuleObj ℤ A₀] [ModuleObj ℤ A₀'] [ModuleObj ℤ DA] [ModuleObj ℤ DA']
  {J J' : Type} [Finite J] [Finite J'] {N : LineBundle A₀.left J} {M : LineBundle A₀'.left J'}

/-- **Diagonal period data of a member and its dual at an embedding.** -/
theorem exists_diagonal_dual_periodData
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
    ∃ (vA : Uniformisation DA (ι → ℂ)) (wA' : Uniformisation DA' (ι → ℂ)) (κA κA' : ℝ)
      (tA' : ι → ℂ), 0 < κA ∧ 0 < κA' ∧ (∀ j, tA' j ≠ 0) ∧
      IsPeriodDatumOn A zA σ ((fibrePointEquiv hrA).toAddMonoidHom.comp vA.expMap) vA.lattice
        (1 : Matrix ι ι ℂ) κA ∧
      IsPeriodDatumOn A' zA' σ ((fibrePointEquiv hrA').toAddMonoidHom.comp wA'.expMap) wA'.lattice
        (Matrix.diagonal tA') κA' ∧
      wA'.lattice = (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule vA.lattice ∧
      IsConjDualPair (σ₀ := σ₀.comp (algebraMap (𝓞 K) K)) (σ := σ.comp (algebraMap (𝓞 K) K))
        s N rA₀ rA₀' rA rA' uA uA' vA wA' := by
  have hs' : s.toRingHom.comp (σ₀.comp (algebraMap (𝓞 K) K)) = σ.comp (algebraMap (𝓞 K) K) :=
    RingHom.ext fun x ↦ hs _
  obtain ⟨vA, κA, hκA, hperA⟩ := exists_uniformisation_periodMatrix_one hzA hrA u₁
  obtain ⟨wA', hlat, PA⟩ := exists_conjDualPair (σ₀ := σ₀.comp (algebraMap (𝓞 K) K))
    (σ := σ.comp (algebraMap (𝓞 K) K)) (M := M) s hs' hrA₀ hrA₀' hrA hrA' uA uA' hu' emb par emb'
    par' hd' vA
  obtain ⟨P', κA', hP', hκA', hperA'⟩ := exists_isPeriodDatumOn_of_uniformisation hzA' hrA' wA'
  have hdiag : P' = Matrix.diagonal fun j ↦ P' j j := by
    refine periodMatrix_diagonal_of_endos hzA' hrA' wA' hperA' hP' fun j k hjk ↦ ?_
    obtain ⟨α, hα, α', hα', α₀, hα₀, α₀', hα₀', β₀, hβ₀, n, αD, αD', τ, τ', χ, sq₀, sq₀', sqD,
      sqD', hn, hiso, hM, hM', hl₀, hl₀', hconj, hne⟩ := hsep j k hjk
    refine ⟨α', hα', αD', τ', sqD', hM', fun x ↦ ?_, hne⟩
    have haddD : IsAdditive αD := by
      obtain ⟨ψ, hψ, sq⟩ := exists_baseChangeHom hrA hrA α
      rwa [baseChangeHom_ext hrA sqD sq]
    have haddD' : IsAdditive αD' := by
      obtain ⟨ψ, hψ, sq⟩ := exists_baseChangeHom hrA' hrA' α'
      rwa [baseChangeHom_ext hrA' sqD' sq]
    obtain ⟨L, hL⟩ := exists_lift αD vA vA
    obtain ⟨S', hS'⟩ := exists_lift αD' wA' wA'
    have hLd (u : ι → ℂ) : L u = fun i ↦ σ (τ i) * u i := by
      rw [lift_endo_eq_of_periodMatrix_one hzA hrA vA hperA α αD sqD L hL u, hM,
        Matrix.diagonal_map (map_zero σ)]
      ext i
      rw [Matrix.mulVec_diagonal]
    let T : (ι → ℂ) →L[ℂ] (ι → ℂ) := ContinuousLinearMap.pi fun i ↦ χ i • ContinuousLinearMap.proj i
    let T' : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
      ContinuousLinearMap.pi fun i ↦ conj (χ i) • ContinuousLinearMap.proj i
    have hadj := hodgePeriodPairing_embedding_lift_adjoint
      (σ₀ := σ₀.comp (algebraMap (𝓞 K) K)) (σ := σ.comp (algebraMap (𝓞 K) K)) (MA' := M) s hrA₀
      hrA₀' PA PA emb par emb' par' par α α' α₀ sq₀ α₀' sq₀' T T' (fun a ↦ hl₀ a)
      (fun w ↦ hl₀' w) (fun w z ↦ hodgePeriodPairing_diagonal_adjoint χ w z) β₀ hn hiso αD sqD
      αD' sqD' L S' hL hS'
    have hS'd : S' x = fun i ↦ conj (σ (τ i)) * x i :=
      eq_diagonal_conj_of_adjoint (fun i ↦ σ (τ i)) S'
        (fun w z ↦ by rw [hadj w z, hLd]) x
    rw [← hS', hS'd]
    congr 1
    funext i
    rw [hconj]
  refine ⟨vA, wA', κA, κA', fun j ↦ P' j j, hκA, hκA', fun j hj ↦ hP' ?_, hperA, ?_, hlat, PA⟩
  · rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  · rw [← hdiag]
    exact hperA'

end New.Arakelov

import New.Derivatives.Vacuum.FibreDualPeriodData

/-!
# Period tables of a member and its dual at all embeddings, with `κ κ' = 1`

Let `A`, `A'` be group objects over `𝓞 K` with eigen-charts `zA`, `zA'` at the origin, and suppose
that at one embedding `σ₀` the complex fibres are a dual pair of complex tori (uniformised by
`ℂ^ι` with period lattices dual for the Hodge pairing, with projective embeddings).

`exists_hodgeDual_periodTables`: there are tables `t`, `t'` of non-zero complex numbers and
positive reals `κ`, `κ'`, indexed by ALL embeddings `σ` of `K`, with

* `IsPeriodDatum A zA σ (diag (t σ)) (κ σ)` and `IsPeriodDatum A' zA' σ (diag (t' σ)) (κ' σ)`,
* `κ σ · κ' σ = 1`.

These are the period-data clauses of the hypothesis `h_pair` of
`yuanZhangAveraged_of_hodgeDual_markedHeight_avg` and
`avg_height_eq_avg_hodgeMarkedHeight_sub_quarter_log_discr` (`YuanZhangHodgeBridge.lean`): the
same charts, the same group objects, the canonical `ℤ`-module structures.

At each embedding `σ` the input is: an automorphism `s` of `ℂ` with `s ∘ σ₀ = σ`, complex fibres
of `A`, `A'` at `σ`, one uniformisation of the fibre of `A`, and for any two directions a complex
multiplication separating them (additive endomorphisms of `A`, `A'` with diagonal tangent
matrices `τ`, `τ'`, `σ (τ' i) = conj (σ (τ i))`, whose fibres at `σ₀` are diagonal with conjugate
entries and the fibre of the first is an isogeny). The tables come from
`exists_diagonal_dual_periodData` (period matrices `1` and `diag t'` on the conjugate dual pair),
and `κ κ' = 1` from `kappa_mul_kappa_eq_one` because the period lattices at `σ` are Hodge dual.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety
open ERH.VacuumDescent.CubicalFibreModel
open scoped MonoidalCategory ComplexConjugate

namespace New.Arakelov

variable {K : Type} [Field K] [NumberField K] {A A' : Over (Spec (of (𝓞 K)))} [AddObj A]
  [AddObj A'] [ModuleObj ℤ A] [ModuleObj ℤ A'] {ι : Type} [Fintype ι] [DecidableEq ι]
  {VA : A.left.Opens} {zA : ι → Γ(A.left, VA)} {VA' : A'.left.Opens} {zA' : ι → Γ(A'.left, VA')}
  {mA mA' : ℤ → Matrix ι ι (of K)} {σ₀ : K →+* ℂ}
  {A₀ A₀' : Over (Spec (of ℂ))} [IsAbelianScheme A₀] [IsAbelianScheme A₀'] [ModuleObj ℤ A₀]
  [ModuleObj ℤ A₀'] {J J' : Type} [Finite J] [Finite J'] {N : LineBundle A₀.left J}
  {M : LineBundle A₀'.left J'}

/-- **Period tables of a member and its dual at all embeddings, with `κ κ' = 1`.** -/
theorem exists_hodgeDual_periodTables [Nonempty ι]
    (hzA : IsLieChart A (genericBase K) VA zA mA) (hzA' : IsLieChart A' (genericBase K) VA' zA' mA')
    {rA₀ : (Over.map (complexBase σ₀)).obj A₀ ⟶ A} (hrA₀ : IsGroupBaseChange (complexBase σ₀) rA₀)
    {rA₀' : (Over.map (complexBase σ₀)).obj A₀' ⟶ A'}
    (hrA₀' : IsGroupBaseChange (complexBase σ₀) rA₀')
    (uA : Uniformisation A₀ (ι → ℂ)) (uA' : Uniformisation A₀' (ι → ℂ))
    (hu' : uA'.lattice = (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule uA.lattice)
    (emb : N.IsProjEmbedding A₀.hom) (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding A₀'.hom) (par' : M.picClass.ParallelogramLaw)
    {d : ℕ} (hd' : SmoothOfRelativeDimension d A₀'.hom)
    (fibres : ∀ σ : K →+* ℂ, ∃ (s : ℂ ≃+* ℂ) (DA DA' : Over (Spec (of ℂ))) (_ : AddObj DA)
      (_ : IsAbelianScheme DA') (_ : ModuleObj ℤ DA) (_ : ModuleObj ℤ DA')
      (rA : (Over.map (complexBase σ)).obj DA ⟶ A) (rA' : (Over.map (complexBase σ)).obj DA' ⟶ A')
      (_ : IsGroupBaseChange (complexBase σ) rA) (_ : IsGroupBaseChange (complexBase σ) rA')
      (_ : Uniformisation DA (ι → ℂ)),
      (∀ x, s (σ₀ x) = σ x) ∧
      ∀ j k : ι, j ≠ k → ∃ (α : A ⟶ A) (_ : IsAdditive α) (α' : A' ⟶ A')
        (_ : IsAdditive α') (α₀ : A₀ ⟶ A₀) (_ : IsAdditive α₀) (α₀' : A₀' ⟶ A₀')
        (_ : IsAdditive α₀') (β₀ : A₀ ⟶ A₀) (_ : IsAdditive β₀) (n : ℕ) (αD : DA ⟶ DA)
        (αD' : DA' ⟶ DA') (τ τ' : ι → K) (χ : ι → ℂ),
        α₀.left ≫ rA₀.left = rA₀.left ≫ α.left ∧ α₀'.left ≫ rA₀'.left = rA₀'.left ≫ α'.left ∧
        αD.left ≫ rA.left = rA.left ≫ α.left ∧ αD'.left ≫ rA'.left = rA'.left ≫ α'.left ∧
        n ≠ 0 ∧ α₀ ≫ β₀ = n • 𝟙 A₀ ∧
        LinearMap.toMatrix' (tangentMapₗ α zA hzA hzA (genDualBase_eq K)) = Matrix.diagonal τ ∧
        LinearMap.toMatrix' (tangentMapₗ α' zA' hzA' hzA' (genDualBase_eq K)) =
          Matrix.diagonal τ' ∧
        (∀ x : ι → ℂ, uA.expMap (fun i ↦ χ i * x i) = uA.expMap x ≫ α₀) ∧
        (∀ x : ι → ℂ, uA'.expMap (fun i ↦ conj (χ i) * x i) = uA'.expMap x ≫ α₀') ∧
        (∀ i, σ (τ' i) = conj (σ (τ i))) ∧ τ' j ≠ τ' k) :
    ∃ (t t' : (K →+* ℂ) → ι → ℂ) (κ κ' : (K →+* ℂ) → ℝ),
      (∀ σ i, t σ i ≠ 0) ∧ (∀ σ i, t' σ i ≠ 0) ∧ (∀ σ, 0 < κ σ) ∧ (∀ σ, 0 < κ' σ) ∧
      (∀ σ, κ σ * κ' σ = 1) ∧
      (∀ σ : K →+* ℂ, IsPeriodDatum A zA σ (Matrix.diagonal (t σ)) (κ σ)) ∧
      (∀ σ : K →+* ℂ, IsPeriodDatum A' zA' σ (Matrix.diagonal (t' σ)) (κ' σ)) := by
  have h (σ : K →+* ℂ) : ∃ (t t' : ι → ℂ) (κ κ' : ℝ), (∀ i, t i ≠ 0) ∧ (∀ i, t' i ≠ 0) ∧
      0 < κ ∧ 0 < κ' ∧ κ * κ' = 1 ∧ IsPeriodDatum A zA σ (Matrix.diagonal t) κ ∧
      IsPeriodDatum A' zA' σ (Matrix.diagonal t') κ' := by
    obtain ⟨s, DA, DA', _, _, _, _, rA, rA', hrA, hrA', u₁, hs, hsep⟩ := fibres σ
    obtain ⟨vA, wA', κA, κA', tA', hκA, hκA', ht', hperA, hperA', hlat, -⟩ :=
      exists_diagonal_dual_periodData hzA hzA' s hs hrA₀ hrA₀' hrA hrA' uA uA' hu' emb par emb'
        par' hd' u₁ hsep
    refine ⟨fun _ ↦ 1, tA', κA, κA', fun _ ↦ one_ne_zero, ht', hκA, hκA', ?_, ?_, ?_⟩
    · rw [hlat] at hperA'
      exact kappa_mul_kappa_eq_one hκA hκA' hperA hperA'
    · rw [Matrix.diagonal_one]
      exact (isPeriodDatum_iff_exists_on A zA).mpr ⟨_, _, hperA⟩
    · exact (isPeriodDatum_iff_exists_on A' zA').mpr ⟨_, _, hperA'⟩
  choose t t' κ κ' ht ht' hκ hκ' hκκ hper hper' using h
  exact ⟨t, t', κ, κ', ht, ht', hκ, hκ', hκκ, hper, hper'⟩

end New.Arakelov

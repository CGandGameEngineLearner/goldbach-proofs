import New.Derivatives.Vacuum.PolarisationFrame
import New.Derivatives.Vacuum.HodgeDualOfRiemannForm
import New.Derivatives.Vacuum.AlgebraicThetaPowers

/-!
# The polarisation of a projective embedding as a morphism to the Hodge dual torus

Let `A`, `A'` be complex abelian varieties with projective embeddings satisfying the parallelogram
law, uniformised by `ℂ^ι` with period lattices `Λ` and the dual of `Λ` for the Hodge pairing
`(Σ Im (w_i conj z_i)) / π` (so `A'` is the dual complex torus of `A`). Let `N` be the embedding
line bundle of `A`. Then there are a frame of `N` with a positive Appell–Humbert form `B`, a
complex linear isomorphism `h` with `⟨h a, z⟩ = E_B(a, z)`, and an additive morphism
`lam : A ⟶ A'` that lifts to `h`; its kernel on points is the image of the dual lattice of `B`
(`exists_polarisationHom`).

This produces, at one complex embedding, all the hypotheses of
`exists_uniformisation_hodgeDual_conj` on the pair (variety, dual): the morphism `lam` is the
polarisation of `N`, and it is algebraic because a complex linear map carrying periods to periods
is (`existsUnique_hom_of_periodMap`).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.Space Complex
open scoped MonoidalCategory ComplexConjugate

namespace ERH.VacuumDescent.CubicalFibreModel

variable {A A' : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] [IsAbelianScheme A']
  {J J' : Type} [Finite J] [Finite J'] {N : LineBundle A.left J} {M : LineBundle A'.left J'}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The polarisation of a projective embedding, as a morphism to the Hodge dual torus.** -/
theorem exists_polarisationHom (u : Uniformisation A (ι → ℂ)) (u' : Uniformisation A' (ι → ℂ))
    (hu' : u'.lattice = (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule u.lattice)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding A'.hom) (par' : M.picClass.ParallelogramLaw) :
    ∃ (B : RealComplexForm (ι → ℂ)) (χ : (ι → ℂ) → ℂ)
      (F : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1)
      (h : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) (lam : A ⟶ A') (n : ℕ),
      IsAppellHumbert (L := u.lattice) B χ ∧
      (∀ l ∈ u.lattice, ∀ z i,
        F.value (z + l) i = χ l * exp (B l z + B l l / 2) * F.value z i) ∧
      (∀ a : ι → ℂ, a ≠ 0 → 0 < B.riemannForm a (Complex.I • a)) ∧
      n ≠ 0 ∧ (∀ a ∈ RealComplexForm.dualLattice (L := u.lattice) B, n • a ∈ u.lattice) ∧
      (∀ a z, ERH.Colmez.hodgePeriodPairing ι (h a) z = B.riemannForm a z) ∧
      IsAdditive lam ∧ (∀ a, u.expMap a ≫ lam = u'.expMap (h a)) ∧
      ∀ a, u.expMap a ≫ lam = 0 ↔ a ∈ RealComplexForm.dualLattice (L := u.lattice) B := by
  obtain ⟨B, χ, F, data, shift, pos, n, hn0, hn⟩ := exists_posFrame u N emb par
  obtain ⟨h, hh⟩ := exists_hodgeRepEquiv B data.re_symm pos
  have hmem (a : ι → ℂ) :
      h a ∈ u'.lattice ↔ a ∈ RealComplexForm.dualLattice (L := u.lattice) B := by
    rw [hu', mem_dualSubmodule_hodgePeriodPairing_iff u.lattice B h hh,
      ContinuousLinearEquiv.symm_apply_apply]
  have period : ∀ l ∈ u.lattice, (h : (ι → ℂ) →L[ℂ] (ι → ℂ)) l ∈ u'.lattice :=
    fun l hl ↦ (hmem l).mpr (data.le_dualLattice hl)
  obtain ⟨lam, ⟨hadd, hlam⟩, -⟩ := existsUnique_hom_of_periodMap u u'
    (h : (ι → ℂ) →L[ℂ] (ι → ℂ)) period emb par emb' par'
  refine ⟨B, χ, F, h, lam, n, data, shift, pos, hn0, hn, hh, hadd, hlam, fun a ↦ ?_⟩
  rw [hlam, ← hmem, u'.eq_zero_iff]
  rfl

end ERH.VacuumDescent.CubicalFibreModel

import New.Derivatives.Vacuum.HodgeDualConjugate
import New.Derivatives.Vacuum.PolarisationHom
import New.Derivatives.Vacuum.ConjugateHom
import New.Derivatives.Vacuum.MarkedGenericFibre

/-!
# The conjugate of a dual pair of complex tori is a dual pair

Let `A`, `A'` be complex abelian varieties with projective embeddings, uniformised by `ℂ^ι` with
period lattices `Λ` and the dual of `Λ` for the Hodge pairing `(Σ Im (w_i conj z_i)) / π` (a dual
pair of complex tori). Let `DA`, `DA'` be their conjugates by an automorphism `σ` of `ℂ`, and `v`
any uniformisation of `DA` by `ℂ^ι`. Then `DA'` has a uniformisation `w'` by `ℂ^ι` whose period
lattice is the Hodge dual of the period lattice of `v`, and the pair `(v, w')` is tied to the pair
at the identity by an algebraic polarisation (`exists_conjDual`).

The tie is recorded as `ConjDualData`: a frame of the embedding line bundle `N` at `u` with
Appell–Humbert form `B`, the complex linear isomorphism `rep` with `⟨rep a, z⟩ = E_B(a, z)`, the
morphism `lam : A ⟶ A'` that lifts to `rep` (the polarisation of `N`), and the same data for the
conjugate line bundle and the conjugate morphism `lamD` at `(v, w')`. Nothing here is assumed
about the conjugates beyond the existence of uniformisations: the polarisation is produced at the
identity by `exists_polarisationHom` and carried over by `exists_uniformisation_hodgeDual_conj`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.Space Complex
open scoped MonoidalCategory ComplexConjugate

namespace ERH.VacuumDescent.CubicalFibreModel

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The conjugate of a line bundle: its pull-back to a base change, as a line bundle on the
underlying scheme of the base change. -/
abbrev conjLine {S S' : Scheme} {b : S' ⟶ S} {A : Over S} {DA : Over S'} {J : Type}
    (N : LineBundle A.left J) (pA : (Over.map b).obj DA ⟶ A) : LineBundle DA.left J :=
  N.pull pA.left

/-- The data tying a dual pair of uniformisations `(v, w')` of the conjugates `DA`, `DA'` to a
dual pair `(u, u')` of `A`, `A'` through the polarisation of a line bundle `N` on `A`. -/
structure ConjDualData (σ : ℂ ≃+* ℂ) {A A' DA DA' : Over (Spec (CommRingCat.of ℂ))} [AddObj A]
    [AddObj A'] [AddObj DA] [AddObj DA'] {J : Type} (N : LineBundle A.left J)
    (pA : (Over.map (specMap σ.toRingHom)).obj DA ⟶ A)
    (pA' : (Over.map (specMap σ.toRingHom)).obj DA' ⟶ A')
    (u : Uniformisation A (ι → ℂ)) (u' : Uniformisation A' (ι → ℂ))
    (v : Uniformisation DA (ι → ℂ)) (w' : Uniformisation DA' (ι → ℂ)) where
  /-- The Appell–Humbert form of the frame of `N` at `u`. -/
  form : RealComplexForm (ι → ℂ)
  /-- The multiplier of the frame of `N` at `u`. -/
  char : (ι → ℂ) → ℂ
  /-- A frame of `N` along `u`. -/
  frame : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1
  data : IsAppellHumbert (L := u.lattice) form char
  shift : ∀ l ∈ u.lattice, ∀ z i,
    frame.value (z + l) i = char l * exp (form l z + form l l / 2) * frame.value z i
  /-- A nonzero integer that sends the dual lattice of the form into the period lattice. -/
  exponent : ℕ
  exponent_ne : exponent ≠ 0
  exponent_mem : ∀ a ∈ RealComplexForm.dualLattice (L := u.lattice) form, exponent • a ∈ u.lattice
  /-- The complex linear isomorphism representing the Riemann form by the Hodge pairing. -/
  rep : (ι → ℂ) ≃L[ℂ] (ι → ℂ)
  rep_pairing : ∀ a z, ERH.Colmez.hodgePeriodPairing ι (rep a) z = form.riemannForm a z
  /-- The polarisation of `N`, as a morphism to the dual. -/
  lam : A ⟶ A'
  lam_additive : IsAdditive lam
  lam_lift : ∀ a, u.expMap a ≫ lam = u'.expMap (rep a)
  rep_mem : ∀ a, rep a ∈ u'.lattice ↔ a ∈ RealComplexForm.dualLattice (L := u.lattice) form
  /-- The Appell–Humbert form of the frame of the conjugate line bundle at `v`. -/
  formD : RealComplexForm (ι → ℂ)
  /-- The multiplier of the frame of the conjugate line bundle at `v`. -/
  charD : (ι → ℂ) → ℂ
  /-- A frame of the conjugate line bundle along `v`. -/
  frameD : AnalyticPowerFrame (conjLine N pA) (atGeneric (O := ℂ) v.expMap) 1
  dataD : IsAppellHumbert (L := v.lattice) formD charD
  shiftD : ∀ l ∈ v.lattice, ∀ z i,
    frameD.value (z + l) i = charD l * exp (formD l z + formD l l / 2) * frameD.value z i
  /-- The isomorphism representing the Riemann form of the conjugate by the Hodge pairing. -/
  repD : (ι → ℂ) ≃L[ℂ] (ι → ℂ)
  repD_pairing : ∀ a z, ERH.Colmez.hodgePeriodPairing ι (repD a) z = formD.riemannForm a z
  /-- The conjugate of the polarisation. -/
  lamD : DA ⟶ DA'
  lamD_additive : IsAdditive lamD
  lamD_square : lamD.left ≫ pA'.left = pA.left ≫ lam.left
  lamD_lift : ∀ a, v.expMap a ≫ lamD = w'.expMap (repD a)

variable {A A' DA DA' : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme A] [IsAbelianScheme A']
  [AddObj DA] [AddObj DA'] [ModuleObj ℤ A] [ModuleObj ℤ A'] [ModuleObj ℤ DA] [ModuleObj ℤ DA']
  {J J' : Type} [Finite J] [Finite J'] {N : LineBundle A.left J} {M : LineBundle A'.left J'}

/-- **The conjugate of a dual pair is a dual pair.** -/
theorem exists_conjDual (σ : ℂ ≃+* ℂ)
    {pA : (Over.map (specMap σ.toRingHom)).obj DA ⟶ A}
    (HA : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) pA)
    {pA' : (Over.map (specMap σ.toRingHom)).obj DA' ⟶ A'}
    (HA' : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) pA')
    (u : Uniformisation A (ι → ℂ)) (u' : Uniformisation A' (ι → ℂ))
    (hu' : u'.lattice = (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule u.lattice)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw)
    (emb' : M.IsProjEmbedding A'.hom) (par' : M.picClass.ParallelogramLaw)
    (v : Uniformisation DA (ι → ℂ)) {W' : Type} [FinComplexSpace W']
    (x' : Uniformisation DA' W') (hdim : Module.finrank ℂ (ι → ℂ) = Module.finrank ℂ W') :
    ∃ w' : Uniformisation DA' (ι → ℂ),
      w'.lattice = (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule v.lattice ∧
      Nonempty (ConjDualData σ N pA pA' u u' v w') := by
  obtain ⟨B, χ, F, h, lam, n, data, shift, -, hn0, hn, hh, hadd, hlam, hker⟩ :=
    exists_polarisationHom (M := M) u u' hu' emb par emb' par'
  obtain ⟨lamD, haddD, hsq⟩ := exists_baseChangeHom HA HA' lam
  have embD : (conjLine N pA).IsProjEmbedding DA.hom := emb.of_isPullback HA.isPullback
  have parD : (conjLine N pA).picClass.ParallelogramLaw := HA.parallelogram_pull N.picClass par
  obtain ⟨BD, χD, FD, dataD, shiftD, posD, n', hn0', hn'⟩ :=
    exists_posFrame v (conjLine N pA) embD parD
  obtain ⟨hD, w', hhD, hw', hexp⟩ := exists_uniformisation_hodgeDual_conj par σ HA HA' lam lamD
    hsq u v F data (fun l hl z i _ ↦ shift l hl z i) rfl FD dataD
    (fun l hl z i _ ↦ shiftD l hl z i) hn0 hn0' hn hn' hker x' hdim dataD.re_symm posD
  refine ⟨w', hw', ⟨⟨B, χ, F, data, shift, n, hn0, hn, h, hh, lam, hadd, hlam, fun a ↦ ?_,
    BD, χD, FD, dataD, shiftD, hD, hhD, lamD, haddD, hsq, fun a ↦ (hexp a).symm⟩⟩⟩
  rw [u'.eq_zero_iff, ← hlam, hker]

end ERH.VacuumDescent.CubicalFibreModel

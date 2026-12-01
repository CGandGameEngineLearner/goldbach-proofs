import New.Derivatives.Vacuum.HodgeDualOfRiemannForm

/-!
# The conjugate of a polarisation quotient is uniformised on the Hodge dual lattice

Let `Y` be a complex abelian variety with a line bundle `N` satisfying the parallelogram law and
`lam : Y ⟶ Y'` a morphism whose kernel on points is the image of the dual lattice of the
Appell–Humbert form of `N` (so `Y'` is the dual of `Y` and `lam` the polarisation of `N`). Let `D`,
`D'`, `lamD` be the conjugates of `Y`, `Y'`, `lam` by an automorphism `σ` of `ℂ`, and let `v` be a
uniformisation of `D` by `ℂ^ι` in which the conjugate line bundle has the Appell–Humbert form
`B_D`, with symmetric real part and positive Riemann form. Then `D'` has a uniformisation by `ℂ^ι`
whose period lattice is the dual of the period lattice of `v` for the Hodge pairing
`(Σ Im (w_i conj z_i)) / π`, and whose uniformising map is `v` followed by `lamD` after a complex
linear change of coordinates `h` that represents the Riemann form of `B_D` by the Hodge pairing
(`exists_uniformisation_hodgeDual_conj`).

So the property "the dual is uniformised on the Hodge dual lattice" passes from one complex
embedding to every conjugate: this is the first half of duality at every embedding
(`erh/designs/t4-p1-dual-model-and-hodge-pairing-erh-14.md` §21). The theorem only assembles
`kernel_eq_dualLattice_conj`, `exists_uniformisation_of_kernel` and
`exists_uniformisation_hodgeDual`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.Space Complex
open scoped MonoidalCategory ComplexConjugate

namespace ERH.VacuumDescent.CubicalFibreModel

variable {Y D : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme Y] [AddObj D]
    [ModuleObj ℤ Y] [ModuleObj ℤ D] {I : Type} {N : LineBundle Y.left I}
    {V : Type} [FinComplexSpace V] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The conjugate of the dual is uniformised on the Hodge dual lattice of the conjugate.** -/
theorem exists_uniformisation_hodgeDual_conj {Y' D' : Over (Spec (CommRingCat.of ℂ))} [AddObj Y']
    [AddObj D'] [ModuleObj ℤ Y'] [ModuleObj ℤ D']
    (par : N.picClass.ParallelogramLaw) (σ : ℂ ≃+* ℂ)
    {fD : (Over.map (specMap σ.toRingHom)).obj D ⟶ Y}
    (HD : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) fD)
    {fD' : (Over.map (specMap σ.toRingHom)).obj D' ⟶ Y'}
    (HD' : IsGroupBaseChange (R := ℤ) (specMap σ.toRingHom) fD')
    (lam : Y ⟶ Y') (lamD : D ⟶ D') [IsAdditive lamD]
    (hcompat : lamD.left ≫ fD'.left = fD.left ≫ lam.left)
    (u : Uniformisation Y V) (v : Uniformisation D (ι → ℂ))
    (FY : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1)
    {BY : RealComplexForm V} {χY : V → ℂ} (dataY : IsAppellHumbert (L := u.lattice) BY χY)
    (shiftY : ∀ l ∈ u.lattice, ∀ z i, LandsIn (atGeneric (O := ℂ) u.expMap z) (N.opens i) →
      FY.value (z + l) i = χY l * exp (BY l z + BY l l / 2) * FY.value z i)
    {ND : LineBundle D.left I} (hND : ND = N.pull fD.left)
    (FD : AnalyticPowerFrame ND (atGeneric (O := ℂ) v.expMap) 1)
    {BD : RealComplexForm (ι → ℂ)} {χD : (ι → ℂ) → ℂ}
    (dataD : IsAppellHumbert (L := v.lattice) BD χD)
    (shiftD : ∀ l ∈ v.lattice, ∀ z i,
      LandsIn (atGeneric (O := ℂ) v.expMap z) (ND.opens i) →
      FD.value (z + l) i = χD l * exp (BD l z + BD l l / 2) * FD.value z i)
    {n n' : ℕ} (hn0 : n ≠ 0) (hn0' : n' ≠ 0)
    (hn : ∀ a ∈ RealComplexForm.dualLattice (L := u.lattice) BY, n • a ∈ u.lattice)
    (hn' : ∀ a' ∈ RealComplexForm.dualLattice (L := v.lattice) BD, n' • a' ∈ v.lattice)
    (hKY : ∀ a : V, u.expMap a ≫ lam = 0 ↔ a ∈ RealComplexForm.dualLattice (L := u.lattice) BY)
    {W' : Type} [FinComplexSpace W'] (v' : Uniformisation D' W')
    (hdim : Module.finrank ℂ (ι → ℂ) = Module.finrank ℂ W')
    (hsymm : ∀ a b, (BD a b).re = (BD b a).re)
    (hpos : ∀ a : ι → ℂ, a ≠ 0 → 0 < BD.riemannForm a (Complex.I • a)) :
    ∃ (h : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) (w' : Uniformisation D' (ι → ℂ)),
      (∀ a z, ERH.Colmez.hodgePeriodPairing ι (h a) z = BD.riemannForm a z) ∧
      w'.lattice = (ERH.Colmez.hodgePeriodPairing ι).dualSubmodule v.lattice ∧
      ∀ a, w'.expMap (h a) = v.expMap a ≫ lamD := by
  have hker := kernel_eq_dualLattice_conj par σ HD HD' lam lamD hcompat u v FY dataY shiftY hND FD
    dataD shiftD hn0 hn0' hn hn' hKY
  obtain ⟨w, hw, hwexp⟩ := exists_uniformisation_of_kernel lamD v v'
    (RealComplexForm.dualLattice (L := v.lattice) BD) hker hn0' hn' hdim
  obtain ⟨h, w', hh, hw', hexp⟩ := exists_uniformisation_hodgeDual w v.lattice BD hsymm hpos hw
  exact ⟨h, w', hh, hw', fun a ↦ by rw [hexp, hwexp]⟩

end ERH.VacuumDescent.CubicalFibreModel

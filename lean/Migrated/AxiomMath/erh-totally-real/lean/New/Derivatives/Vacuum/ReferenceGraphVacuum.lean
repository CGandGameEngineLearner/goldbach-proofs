import New.Derivatives.Vacuum.ReferenceGraphPower
import New.Derivatives.Vacuum.ProjectiveVacuumPrincipalization

/-! # The pullback vacuum from a power of the reference polarization -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Variety

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}

/-- On an integral marked graph, a projective power of the reference gives
both the physical signed charts and an algebraic section on the multiplication
cover. Its exact readings are the inputs to fpqc descent. Only the complex
fibre needs the Rosati pairing. -/
theorem exists_pullbackVacuum_of_referencePower
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) [ModuleObj (𝓞 E) M.group]
    {J : Type} (R : LineBundle M.X J) (cube : R.picClass.CubeLaw)
    (graph : M.line.picClass = traceOneGraphClass (E := E) R.picClass)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (InfinitePlace E × Unit → ℂ))
    (lat : u.lattice = realLattice E Unit)
    (cm : ∀ z, u.expMap (cmActionFock E Unit (traceOneStarInt E) z) = traceOneStarInt E • u.expMap z)
    {d : ℕ} (hd : d ≠ 0) :
    let A := (Over.pullback (complexBase σ)).obj M.group
    let π := ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left
    let c := (R.pull π).picClass
    (∀ {T : Over (Spec (CommRingCat.of ℂ))} (x y : T ⟶ A),
      Pic.pairing (A := A) c (traceOneStarInt E • x) y = Pic.pairing (A := A) c x ((1 - traceOneStarInt E) • y)) →
    HasPolarizedProjectivePower (E := E) (R.pull π) (atGeneric (O := ℂ) u.expMap) d →
    ∃ C : SignedCharts σ M E, C.expMap = markedExpMap u ∧
      ∃ s : ((M.line.pull π).pull ((2*d) • 𝟙 A).left).H0 ℂ, s ≠ 0 ∧
        ∀ z i, LandsIn (C.point ((2*d) • z)) (M.line.opens i) →
          s.val i (CommRingCat.of ℂ) (atGeneric (O := ℂ) u.expMap z) = C.vacuumReading i ((2*d) • z) := by
  intro A π c adj proj
  obtain ⟨cub, cls⟩ := referenceGraph_baseChange M R cube graph σ
  have power := HasPolarizedProjectivePower.traceOneGraph (R.pull π) (M.line.pull π) u cub adj cls proj
  obtain ⟨C, marked, _⟩ := exists_signedCharts_of_referencePower M R cube graph u lat cm hd proj
  obtain ⟨_, L, _, hL, _, sym⟩ := exists_rigidified_symmetric_graphLine (E := E) cube
  have par : M.line.picClass.ParallelogramLaw := by
    rw [graph]
    apply Pic.ParallelogramLaw.of_cubeLaw_of_isSymmetric (traceOneGraphClass_cubeLaw cube)
    rw [← hL]
    exact Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.mpr sym)
  exact ⟨C, marked, C.exists_pullbackVacuum_of_one_power u lat marked par (mul_ne_zero (by decide) hd) power⟩

end ERH.VacuumDescent.CubicalFibreModel

import New.Derivatives.Vacuum.CubicalFibreUniformisation

/-! # The vacuum section in the charts of the marked graph line -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space

namespace ERH.VacuumDescent.CubicalFibreModel.SignedCharts

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))} (C : SignedCharts σ M E)

/-- The holomorphic coefficient of the signed vacuum in an integral chart. -/
def vacuumReading (i : M.chart) (z : InfinitePlace E × Unit → ℂ) : ℂ :=
  (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem z / C.basis z i

theorem analyticAt_vacuumReading {z i} (hi : LandsIn (C.point z) (M.line.opens i)) :
    AnalyticAt ℂ (C.vacuumReading i) z :=
  (analyticAt_of_eventually_differentiableAt (p := z)
    (.of_forall (isThetaFunction_iff_ahMultiplier.mp (stdSpace E Unit).isThetaFunction_vacElem).1)).div
      (C.analytic _ i hi) (C.nonzero _ i hi)

/-- These are section coefficients on the original integral cover. -/
theorem vacuumReading_changeChart {z i j} (hi : LandsIn (C.point z) (M.line.opens i))
    (hj : LandsIn (C.point z) (M.line.opens j)) :
    C.vacuumReading i z = M.line.transition i j _ (C.point z) * C.vacuumReading j z := by
  have tr := C.transition z i j hi hj
  simp only [vacuumReading]
  field_simp [C.nonzero _ i hi, C.nonzero _ j hj]
  linear_combination - (stdSpace E Unit).entireTheta (stdSpace E Unit).vacElem z * tr

/-- The multiplier of the actual vacuum cancels the multiplier of the frame. -/
theorem vacuumReading_add_realImage (a : Unit → E) (ha : a ∈ idealLattice E Unit) (z i)
    (hi : LandsIn (C.point z) (M.line.opens i)) :
    C.vacuumReading i (z + realImage a) = C.vacuumReading i z := by
  have law := isThetaFunction_iff_ahMultiplier.mp (stdSpace E Unit).isThetaFunction_vacElem
  have occupied : LandsIn (C.point (z + realImage a)) (M.line.opens i) := by
    change LandsIn (C.expMap _).left _
    rw [map_add, C.period a ha, add_zero]
    exact hi
  have hn : ahMultiplier a z ≠ 0 := by
    intro h
    exact C.nonzero _ i occupied ((C.automorphy a ha z i hi).trans (by rw [h, zero_mul]))
  simp only [vacuumReading, law.2 a ha z, C.automorphy a ha z i hi]
  exact mul_div_mul_left _ _ hn

/-- Invariance at every period of the specified physical exponential. -/
theorem vacuumReading_add_of_period
    (v : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (InfinitePlace E × Unit → ℂ))
    (lat : v.lattice = realLattice E Unit) (he : C.expMap = markedExpMap v)
    {l : InfinitePlace E × Unit → ℂ} (hl : C.expMap l = 0) (z i)
    (hi : LandsIn (C.point z) (M.line.opens i)) :
    C.vacuumReading i (z + l) = C.vacuumReading i z := by
  rw [he] at hl
  have ker := (markedExpMapOfBaseChange_spec (M := M)
    (Variety.isGroupBaseChange_counit (O := ℤ) (complexBase σ) (A := M.group)) v).2.1 l
  obtain ⟨a, ha, rfl⟩ := mem_realLattice.mp (lat ▸ ker.mp hl)
  exact C.vacuumReading_add_realImage a ha z i hi

theorem exists_nonzero_vacuumReading :
    ∃ z i, LandsIn (C.point z) (M.line.opens i) ∧ C.vacuumReading i z ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp (stdSpace E Unit).entireTheta_vacElem_ne_zero
  obtain ⟨i, hi⟩ := M.line.exists_landsIn (C.point z)
  exact ⟨z, i, hi, div_ne_zero hz (C.nonzero z i hi)⟩

end ERH.VacuumDescent.CubicalFibreModel.SignedCharts

import New.Derivatives.Vacuum.ProjectiveVacuumSection
import New.Derivatives.Vacuum.CubicalFrameRoot
import New.Derivatives.Vacuum.SignedVacuumReadings
import New.Derivatives.Vacuum.PrincipalThetaMarking

/-!
# Projective construction of the marked vacuum on the integral graph

One marked projective power realizes the exact vacuum coefficient on its
multiplication cover. When the preceding power is globally generated,
the degree-one complex section feeds the integral principalization theorem.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Variety

namespace ERH.VacuumDescent.CubicalFibreModel

section Fibre

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}
  {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

private abbrev fibreLine (σ : K →+* ℂ) (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) :
    LineBundle ((Over.pullback (complexBase σ)).obj M.group).left M.chart :=
  M.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left

private theorem parallelogram_fibre (par : M.line.picClass.ParallelogramLaw) :
    Pic.ParallelogramLaw (A := (Over.pullback (complexBase σ)).obj M.group) (fibreLine σ M).picClass := by
  let base := isGroupBaseChange_counit (O := ℤ) (complexBase σ) (A := M.group)
  intro T x y
  have hpt (v : T ⟶ (Over.pullback (complexBase σ)).obj M.group) :
      Pic.atPoint (A := (Over.pullback (complexBase σ)).obj M.group) (fibreLine σ M).picClass v =
      Pic.atPoint (A := M.group) (T := (Over.map (complexBase σ)).obj T) M.line.picClass (base.pointEquiv v) :=
    base.atPoint_picClass_pull v
  simp only [hpt, map_add, map_sub, map_zero]
  exact par (base.pointEquiv x) (base.pointEquiv y)

/-- The signed local coefficients on the complex pullback of the arithmetic line. -/
theorem SignedCharts.fibre_readings (C : SignedCharts σ M E)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (InfinitePlace E × Unit → ℂ))
    (lat : u.lattice = realLattice E Unit) (marked : C.expMap = markedExpMap u) :
    let e := atGeneric (O := ℂ) u.expMap
    let L := fibreLine σ M
    (∀ z i, LandsIn (e z) (L.opens i) ↔ LandsIn (C.point z) (M.line.opens i)) ∧
    (∀ z i, LandsIn (e z) (L.opens i) → AnalyticAt ℂ (C.vacuumReading i) z) ∧
    (∀ z i j, LandsIn (e z) (L.opens i) → LandsIn (e z) (L.opens j) →
      C.vacuumReading i z = L.transition i j _ (e z) * C.vacuumReading j z) ∧
    (∀ l ∈ u.lattice, ∀ z i, LandsIn (e z) (L.opens i) → C.vacuumReading i (z + l) = C.vacuumReading i z) := by
  let π := ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left
  let base := isGroupBaseChange_counit (O := ℤ) (complexBase σ) (A := M.group)
  have point (z) : atGeneric (O := ℂ) u.expMap z ≫ π = C.point z := by
    change _ = (C.expMap z).left
    rw [marked]
    exact (complexPointEquiv_left base (u.expMap z)).symm
  have lands (z i) : LandsIn (atGeneric (O := ℂ) u.expMap z) ((M.line.pull π).opens i) ↔
      LandsIn (C.point z) (M.line.opens i) := by rw [LineBundle.pull_opens, landsIn_preimage, point]
  refine ⟨lands, fun z i hi ↦ C.analyticAt_vacuumReading ((lands z i).mp hi), ?_, ?_⟩
  · intro z i j hi hj
    change _ = M.line.transition i j (.of ℂ) (atGeneric (O := ℂ) u.expMap z ≫ π) * _
    rw [point]
    exact C.vacuumReading_changeChart ((lands z i).mp hi) ((lands z j).mp hj)
  · intro l hl z i hi
    apply C.vacuumReading_add_of_period u lat marked _ z i ((lands z i).mp hi)
    rw [marked]
    exact ((markedExpMapOfBaseChange_spec (M := M) base u).2.1 l).mpr hl

/-- On the given signed charts, realize the literal Weil vacuum on the
multiplication cover of one marked positive power. The coefficient is valid
over every lift, including zeros of the vacuum. -/
theorem SignedCharts.exists_pullbackVacuum_of_one_power
    (C : SignedCharts σ M E)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (InfinitePlace E × Unit → ℂ))
    (lat : u.lattice = realLattice E Unit) (marked : C.expMap = markedExpMap u)
    (par : M.line.picClass.ParallelogramLaw) {d : ℕ} (hd : d ≠ 0)
    (proj : HasPolarizedProjectivePower (E := E)
      (M.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left)
      (atGeneric (O := ℂ) u.expMap) d) :
    ∃ s : ((M.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left).pull
        (d • 𝟙 ((Over.pullback (complexBase σ)).obj M.group)).left).H0 ℂ, s ≠ 0 ∧
      ∀ z i, LandsIn (C.point (d • z)) (M.line.opens i) →
        s.val i (CommRingCat.of ℂ) (atGeneric (O := ℂ) u.expMap z) = C.vacuumReading i (d • z) := by
  obtain ⟨lands, ha, hc, hp⟩ := C.fibre_readings u lat marked
  obtain ⟨s, hs⟩ := exists_pullbackSection_of_projective_power u lat (parallelogram_fibre par) hd proj
    (fun z i ↦ C.vacuumReading i z) ha hc hp
  have read (z i) (hi : LandsIn (C.point (d • z)) (M.line.opens i)) := hs z i ((lands _ _).mpr hi)
  refine ⟨s, ?_, read⟩
  obtain ⟨z,i,hi,hz⟩ := C.exists_nonzero_vacuumReading
  let v := (d : ℂ)⁻¹ • z
  have hv : d • v = z := by simp [v, ← Nat.cast_smul_eq_nsmul ℂ d, hd]
  have hvread := read v i (hv.symm ▸ hi)
  rw [hv] at hvread
  intro he
  exact hz (hvread.symm.trans (he ▸ rfl))

/-- If the preceding power is globally generated, the section is realized
directly in the original degree-one fibre. Every occupied signed chart reads
the Weil vacuum with its prescribed scalar. -/
theorem SignedCharts.exists_graphVacuum_of_generated_twist (C : SignedCharts σ M E)
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) (InfinitePlace E × Unit → ℂ))
    (lat : u.lattice = realLattice E Unit) (marked : C.expMap = markedExpMap u)
    (par : M.line.picClass.ParallelogramLaw) {d : ℕ} {J : Type}
    {N : LineBundle ((Over.pullback (complexBase σ)).obj M.group).left J}
    (cls : N.picClass = d • (M.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left).picClass)
    (generated : N.IsLinearSystem)
    (upper : HasPolarizedProjectivePower (E := E)
      (M.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left)
      (atGeneric (O := ℂ) u.expMap) (d+1)) :
    ∃ s : LineBundle.H0 (X := ((Over.pullback (complexBase σ)).obj M.group).left)
        (M.line.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app M.group).left) ℂ, s ≠ 0 ∧
      ∀ z i, LandsIn (C.point z) (M.line.opens i) →
        s.val i (CommRingCat.of ℂ) (atGeneric (O := ℂ) u.expMap z) = C.vacuumReading i z := by
  obtain ⟨lands, ha, hc, hp⟩ := C.fibre_readings u lat marked
  obtain ⟨K', P, b, T, χ, hclass, ⟨h⟩, form⟩ := upper
  have h' : HasThetaCoords u.lattice (atGeneric (O := ℂ) u.expMap) P T χ b := lat ▸ h
  have range := thetaSpace_le_range_of_marked_power u lat (parallelogram_fibre par) (Nat.succ_ne_zero d)
    hclass h' (by rwa [map_nsmul])
  have eqcls : ((fibreLine σ M).mul N).picClass = P.picClass := by
    change (fibreLine σ M).picClass + N.picClass = P.picClass
    rw [cls, hclass, succ_nsmul']
  obtain ⟨s, hs⟩ := exists_section_of_generated_twist u generated h' range eqcls
    (fun z i ↦ C.vacuumReading i z) ha hc hp
  have read (z i) (hi : LandsIn (C.point z) (M.line.opens i)) := hs z i ((lands z i).mpr hi)
  refine ⟨s, ?_, read⟩
  obtain ⟨z,i,hi,hz⟩ := C.exists_nonzero_vacuumReading
  intro he
  exact hz ((read z i hi).symm.trans (he ▸ rfl))

end Fibre

/-- The marked projective powers construct the primitive integral generator.
All section inputs of the geometric principalization caller are discharged. -/
theorem exists_marked_principalModel_of_consecutive_powers
    {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K))))
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace (P.E n) × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (par : M.line.picClass.ParallelogramLaw)
    (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line)
    (law : HasTraceOnePicardLaw
      (M.line.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app M.group).left)
      (atGeneric (O := ℂ) u.expMap))
    {d : ℕ} {J : Type}
    {N : LineBundle ((Over.pullback (complexBase K.val.toRingHom)).obj M.group).left J}
    (cls : N.picClass = d • (M.line.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app M.group).left).picClass)
    (generated : N.IsLinearSystem)
    (upper : HasPolarizedProjectivePower (E := P.E n)
      (M.line.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app M.group).left)
      (atGeneric (O := ℂ) u.expMap) (d+1)) :
    HasMarkedPrincipalization (P := P) (n := n) u symm := by
  obtain ⟨C, marked, _⟩ := exists_signedCharts_of_one_power M u lat par law (Nat.succ_ne_zero d) upper
  obtain ⟨s, hs, _⟩ := C.exists_graphVacuum_of_generated_twist u lat marked par cls generated upper
  exact exists_marked_principalModel_of_geometric_section u lat C marked s hs par symm

end ERH.VacuumDescent.CubicalFibreModel

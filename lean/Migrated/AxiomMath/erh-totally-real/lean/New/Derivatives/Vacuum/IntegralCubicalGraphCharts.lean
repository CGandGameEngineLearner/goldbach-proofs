import New.Derivatives.Vacuum.CubicalFrameRoot

/-! # The integral trace-one graph and its marked signed charts -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space

namespace ERH.VacuumDescent.CubicalFibreModel

/-- Choose one rigidified symmetric line over the integers before any section
or complex embedding. Its positive projective power on a marked fibre
determines all six signed chart fields and the integral torsion readings. -/
theorem exists_integralGraph_of_one_power {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 E) A]
    (c : Pic A.left) (cube : c.CubeLaw)
    (adj : ∀ {T : Over (Spec (CommRingCat.of (𝓞 K)))} (x y : T ⟶ A),
      c.pairing (traceOneStarInt E • x) y = c.pairing x ((1 - traceOneStarInt E) • y)) :
    ∃ (I : Type) (L : LineBundle A.left I) (r : I → PointFn (Spec (CommRingCat.of (𝓞 K))))
        (hr : (L.pull (0 : Over.mk (𝟙 _) ⟶ A).left).IsFrame r) (par : L.picClass.ParallelogramLaw),
      L.picClass = traceOneGraphClass (E := E) c ∧ (L.pull (-𝟙 A).left).IsIsomorphic L ∧
      ∀ {σ : K →+* ℂ} (v : Uniformisation ((Over.pullback (complexBase σ)).obj A)
          (InfinitePlace E × Unit → ℂ)) {d : ℕ}, d ≠ 0 → v.lattice = realLattice E Unit →
        (∀ z, v.expMap (cmActionFock E Unit (traceOneStarInt E) z) = traceOneStarInt E • v.expMap z) →
        HasPolarizedProjectivePower (E := E)
          (L.pull ((Over.mapPullbackAdj (complexBase σ)).counit.app A).left) (atGeneric (O := ℂ) v.expMap) d →
        ∃ C : SignedCharts σ (ofParallelogram A L r hr par) E, C.expMap = markedExpMap v ∧
          ∀ (S : I → PointFn A.left), L.IsSection S →
            ∀ l : Unit → E, IsIntegral ℤ (ratShift l (C.sectionFunction S) 0) := by
  obtain ⟨I, L, r, hL, hr, sym⟩ := exists_rigidified_symmetric_graphLine (E := E) cube
  have cub : L.picClass.CubeLaw := hL ▸ traceOneGraphClass_cubeLaw (E := E) cube
  have par := Pic.ParallelogramLaw.of_cubeLaw_of_isSymmetric cub
    (Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.2 sym))
  refine ⟨I, L, r, hr, par, hL, sym, ?_⟩
  intro σ v d hd lat cm
  apply exists_signedCharts_of_one_power (ofParallelogram A L r hr par) v lat par _ hd
  let base := Variety.isGroupBaseChange_counit (O := 𝓞 E) (complexBase σ) (A := A)
  let π := ((Over.mapPullbackAdj (complexBase σ)).counit.app A).left
  have point {T : Over (Spec (CommRingCat.of ℂ))} (x : T ⟶ (Over.pullback (complexBase σ)).obj A) :
      Pic.atPoint (A := (Over.pullback (complexBase σ)).obj A) (c.pull π) x =
        Pic.atPoint (A := A) c (base.pointEquiv x) := by
    change Pic.pull x.left (Pic.pull π c) = Pic.pull (x.left ≫ π) c
    rw [Pic.pull_comp]
  apply HasTraceOnePicardLaw.of_cmUniformisation (c := c.pull π) v _ _ _ cm
  · intro T x y z
    simp only [point, map_add, map_zero]
    exact cube (base.pointEquiv x) (base.pointEquiv y) (base.pointEquiv z)
  · intro T x y
    simpa only [Pic.pairing, point, map_add, map_smul, map_zero] using
      adj (base.pointEquiv x) (base.pointEquiv y)
  · change (L.pull π).picClass = _
    rw [← Pic.pull_picClass, hL]
    exact traceOneGraphClass_pull (E := E) (A := A) (A' := (Over.pullback (complexBase σ)).obj A)
      (c := c) base

end ERH.VacuumDescent.CubicalFibreModel

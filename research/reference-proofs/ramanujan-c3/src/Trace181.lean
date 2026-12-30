import PerfectWord181
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module WordComparison
noncomputable section
open scoped Classical
attribute [local instance] SmoothModule.add SmoothModule.linear
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* End ℂ V}
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k (twistAction π η) e) (hc : CompactModuloCenter G k (twistAction π η) e)
  (hu : Cuspidal G k (twistAction π η) e) (hz : Λ.subgroup ≤ (twistAction π η).ker)
  (L : ∀ K : BundleLevel G.group.adelic, ∀ i,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J i)
  (Y : LocalChoice C π v)
  (R : AmbientLegs I J Λ B)


def PerfectTrace : Prop :=
  ∃ Z : PlaceKernel Y, DegreeReadout d Y Z ∧
    ∀ (K : BundleLevel G.group.adelic) i, ∃ U : BundleLevel G.group.adelic, U.group ≤ K.group ∧
      let s := 2 * finrank ℂ (End ℂ (Fin m → ℂ))
      PerfectComparison Y.place.frame Y.place.toGlobal (traceGlue I J Λ v U i)
        (Z.smooth.legs (cosetModule (localLevel G v U) (localLevel_open v U)) s) (R s)

theorem perfect_scalar (eqv : AmbientEquivariance I J Λ R)
    (h : PerfectTrace d I J Λ Y R) : ScalarComparison d I J Λ Y R := by
  rw [scalar_compare_iff d I J Λ Y R eqv,← unit_trace_iff d I J Λ Y R eqv]
  obtain ⟨Z,hZ,h⟩ := h
  refine ⟨Z,hZ,fun K i => ?_⟩
  obtain ⟨U,hU,hw⟩ := h K i
  refine ⟨U,hU,(unit_trace_at_iff I J Λ Y R eqv Z U i _).mp ?_⟩
  exact perfect_window _ _ _ _ _ hw
#print axioms perfect_scalar

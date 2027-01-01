import UnitTrace123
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

omit [IsTopologicalGroup G.group.adelic] in
theorem readout_twist (Z : PlaceKernel Y) (hz : DegreeReadout d Y Z) :
    TwistCenterLaw d Y Z.smooth := by
  intro b y
  have he := CenterKernel.recover Z b (factorShift d Y) y
  exact he.trans (hz b y)

theorem unit_trace_iff (eqv : AmbientEquivariance I J Λ R) :
    UnitTrace d I J Λ Y R ↔ TraceComparison d I J Λ Y R := by
  constructor
  · rintro ⟨Z,hz,h⟩
    refine ⟨Z.smooth,readout_twist d Y Z hz,?_⟩
    intro K i
    obtain ⟨U,hu,hU⟩ := h K i
    exact ⟨U,hu,(unit_trace_at_iff I J Λ Y R eqv Z U i _).mpr hU⟩
  rintro ⟨Z,hz,h⟩
  refine ⟨extractKernel Z,fun b y => hz b y,?_⟩
  intro K i
  obtain ⟨U,hu,hU⟩ := h K i
  refine ⟨U,hu,?_⟩
  intro C g
  exact transport_three_steps (window_comparison _ _ _ _ _ hU) C g
    (unitCoset (localLevel G v U) (localLevel_open v U))

#print axioms unit_trace_iff

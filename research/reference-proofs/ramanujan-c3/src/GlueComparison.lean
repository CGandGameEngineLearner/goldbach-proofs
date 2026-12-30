import LocalGlue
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



def GlueComparison : Prop :=
  ∃ Z : PlaceLegs Y, TwistCenterLaw d Y Z ∧
    ∀ (K : BundleLevel G.group.adelic) i, ∃ U : BundleLevel G.group.adelic, U.group ≤ K.group ∧
      let s := 2 * finrank ℂ (End ℂ (Fin m → ℂ))
      WindowComparison Y.place.frame Y.place.toGlobal (localGlue I J Λ v U i)
        (Z.legs (cosetModule (localLevel G v U) (localLevel_open v U)) s) (R s)

theorem glue_to_deep (h : GlueComparison d I J Λ Y R) : DeepCover d I J Λ Y R := by
  obtain ⟨Z,hz,h⟩ := h
  refine ⟨Z,hz,fun K i => ?_⟩
  obtain ⟨U,hu,e⟩ := h K i
  refine ⟨U,hu,Submodule.subset_span ?_⟩
  exact ⟨cosetModule (localLevel G v U) (localLevel_open v U),localGlue I J Λ v U i,
    glue_equivariant I J Λ v U i,e,_,glue_unit I J Λ v U i⟩

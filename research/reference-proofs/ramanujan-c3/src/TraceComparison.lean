import RecoverTrace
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



def TraceComparison : Prop :=
  ∃ Z : PlaceLegs Y, TwistCenterLaw d Y Z ∧
    ∀ (K : BundleLevel G.group.adelic) i, ∃ U : BundleLevel G.group.adelic, U.group ≤ K.group ∧
      let s := 2 * finrank ℂ (End ℂ (Fin m → ℂ))
      WindowComparison Y.place.frame Y.place.toGlobal (traceGlue I J Λ v U i)
        (Z.legs (cosetModule (localLevel G v U) (localLevel_open v U)) s) (R s)


theorem unweight {U : Type} [AddCommGroup U] [Module ℂ U] {S : Set U}
    (a : ℂ) (ha : a ≠ 0) (x : U) (h : a • x ∈ S) : x ∈ Submodule.span ℂ S := by
  simpa [smul_smul,ha] using (Submodule.span ℂ S).smul_mem a⁻¹ (Submodule.subset_span h)

theorem trace_to_deep (hd : DiscreteTopology ↥((G.group.diagonal k).range ⊔ Λ.subgroup))
    (h : TraceComparison d I J Λ Y R) : DeepCover d I J Λ Y R := by
  obtain ⟨Z,hz,h⟩ := h
  refine ⟨Z,hz,fun K i => ?_⟩
  obtain ⟨U,hu,e⟩ := h K i
  refine ⟨U,hu,unweight _ (glueWeight_ne I J Λ U i hd) _ ?_⟩
  exact ⟨cosetModule (localLevel G v U) (localLevel_open v U),traceGlue I J Λ v U i,
    traceGlue_equivariant I J Λ v U i,e,_,
    congrArg (fun z : (ambientBundle I J Λ).V => glueWeight I J Λ U i • z) (glue_unit I J Λ v U i)⟩

import BundleCells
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


def CellCover : Prop :=
  ∃ Z : PlaceLegs Y, TwistCenterLaw d Y Z ∧
    ∀ K i t, oneCell I J Λ K i t ∈ Submodule.span ℂ
      (WindowImages Y.place (ambientAt I J Λ v) Z R (2 * finrank ℂ (End ℂ (Fin m → ℂ))))

theorem cell_cover_iff : CellCover d I J Λ Y R ↔ WindowCover d I J Λ Y R := by
  constructor
  · rintro ⟨Z,hz,h⟩
    exact ⟨Z,hz,ambient_generated I J Λ _ h⟩
  · rintro ⟨Z,hz,h⟩
    refine ⟨Z,hz,fun K i t => ?_⟩
    rw [h]
    trivial

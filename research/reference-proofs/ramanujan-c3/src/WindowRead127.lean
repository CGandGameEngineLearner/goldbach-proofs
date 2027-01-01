import ReadAt127
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (hr : RationalEval k (twistAction π η) e) (hc : CompactModuloCenter G k (twistAction π η) e)
  (hu : Cuspidal G k (twistAction π η) e) (hz : Λ.subgroup ≤ (twistAction π η).ker)
  (S : BundleOperators k I J Λ B)
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {τ : G.group.localPoints v →* Module.End ℂ W}
  {Q : LocalWD p.frame (localDual B p)}
  {legs : LeviLegFamily C p} {o : NormalizedOrders F}
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

open GRPoint WordComparison Conjectures.GeneralizedRamanujan


variable (P : DegreeSetup k D π)
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J P.Λ K.group) (absoluteGaloisGroup F) B.G B.J n)


theorem window_degree (Y : LocalChoice C π v) (K : BundleLevel G.group.adelic)
    (s : GlobalLabel F ℓ ι B)
    (occ : AppearsAt k I J P.Λ P.hr P.hc P.hu P.hz (fun M => wordOperator (L M)) s K)
    (rel : OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : SectorSupport B (L K)) (hi : SmoothIrreducible π)
    (hw : HasBundleWindow P.d I J P.Λ P.hr P.hc P.hu P.hz (placeLevels I J P.Λ L D Y.place) Y) :
    DegreeWords P.d Y.place s Y.param := by
  intro b hb
  have ht := Y.graph.word_test Y.laws Y.localFactor.1
  have e := (reading_iff_words Y.localFactor.1 (G.group.level v) (level_compact_open k G.group v).1
    (level_compact_open k G.group v).2 Y.center Y.param).mp ht
  let i := globalizeWord (B := B) Y.place b
  let c := localScalar Y.center Y.localFactor.1 P.d b
  have h (x : fixedSpace (twistAction π P.η) K.group) :
      wordOperator (L K) i (embedCusp k I J P.Λ K.group P.hr P.hc P.hu P.hz K.op x) =
      c • embedCusp k I J P.Λ K.group P.hr P.hc P.hu P.hz K.op x := by
    have h₁ := level_word P.d I J P.Λ P.hr P.hc P.hu P.hz (placeLevels I J P.Λ L D Y.place)
      Y hw hi K b hb x
    have h₂ := induced_word B Y.place D (L K) rel ha b
    exact (LinearMap.congr_fun h₂.symm _).trans h₁
  exact (scalar_at_occurrence occ.2.2 rel.commute i c h).trans
    (congrFun e (P.d.degreeWord Y.place (Reynolds.based_orbit D).generates b))

#print axioms window_degree

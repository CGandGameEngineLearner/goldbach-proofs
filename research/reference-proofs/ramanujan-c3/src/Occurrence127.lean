import WindowRead127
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


attribute [local instance] SmoothModule.add SmoothModule.linear

theorem occurrence_degree (Y : LocalChoice C π v) (R : AmbientLegs I J P.Λ B)
    (act : AmbientAction I J P.Λ L R)
    (cover : ScalarComparison P.d I J P.Λ Y (placeAmbient I J P.Λ R D Y.place))
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (h0 : GenericUnitaryCusp G k π)
    (s : GlobalLabel F ℓ ι B) (hs : AmbientOccurs I J P.Λ R P.hr P.hc P.hu P.hz s) :
    DegreeWords P.d Y.place s Y.param := by
  obtain ⟨K,occ⟩ := (ambient_occurs_iff I J P.Λ R P.hr P.hc P.hu P.hz s L act).mp hs
  let _ := occ.2.1
  have rel := restrict_relations (wordOperator R) B.sub ι (L K)
    (intoAmbient I J P.Λ K) (ambient_injective I J P.Λ K)
    (ambient_transition I J P.Λ L R act K) laws
  have ha := restrict_sector B (L K) R (intoAmbient I J P.Λ K)
    (ambient_injective I J P.Λ K) (ambient_transition I J P.Λ L R act K) support
  apply window_degree I J P L Y K s occ rel ha h0.1.1
  obtain ⟨_,_,U,_,x,hx⟩ := occ.2.2
  have nx : x ≠ 0 := by intro h;rw [h,map_zero,map_zero] at hx;exact hx rfl
  let L' := placeLevels I J P.Λ L D Y.place
  let R' := placeAmbient I J P.Λ R D Y.place
  let a := place_action I J P.Λ L R D Y.place act
  have tr := (scalar_compare_iff P.d I J P.Λ Y R' a.2).mp cover
  let hD := trace_to_deep P.d I J P.Λ Y R' P.discrete tr
  let hU := (deep_cover_iff P.d I J P.Λ L' Y R' a).mp hD
  let hC := (unit_cover_iff P.d I J P.Λ L' Y R' a).mp hU
  exact window_from_cover P.d I J P.Λ P.hr P.hc P.hu P.hz L' Y R'
    a ((cell_cover_iff P.d I J P.Λ Y R').mp hC) (P.norm.1.generic h0).1.1 K x nx

#print axioms occurrence_degree

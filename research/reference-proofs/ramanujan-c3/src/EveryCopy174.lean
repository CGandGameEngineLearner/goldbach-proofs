import AcrossCopies174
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
attribute [local instance] SmoothModule.add SmoothModule.linear

open SplitSatake

variable (Y : ∀ w : Ramanujan.Place F, LocalChoice C π w)

theorem every_copy_consequence (K₀ : BundleLevel G.group.adelic)
    (hop : V1Open Y)
    (periods : ∀ w, SquareTensors (Y w).centers)
    (R : AmbientLegs I J P.Λ B)
    (stable : PreservesLevels I J P.Λ R) (eqv : AmbientEquivariance I J P.Λ R)
    (cover : ∀ w, ScalarComparison P.d I J P.Λ (Y w) (placeAmbient I J P.Λ R D (Y w).place))
    (ll : FiniteDetPurity (fun w => (Y w).place) ι)
    (de : MiddleWeight (fun w => (Y w).place) ι)
    (good : ∃ a, (Y a).param.N = 0 ∧ (Y a).place.frame.degree.ker ≤ (Y a).param.r.ker ∧
      BThree (Y a).param)
    (axes : Reduction.RationalBundle (G := G) k P.Λ I J)
    (laws : AmbientIdentities (wordOperator R) B.sub ι)
    (support : SectorSupport B R) (hi : TraceOnGenerators I J P.Λ R)
    (h0 : GenericUnitaryCusp G k π)
    (hℓ : ringChar F ≠ ℓ)
    :
    ∃! A, CuspExtension k I J P.Λ K₀ (fun K => wordOperator (levelSystem I J P.Λ R stable K)) A ∧
      (∃ fs, GlobalCenterReadings Y fs) ∧
      ∀ fs, GlobalCenterReadings Y fs →
      ∀ e' : V →ₗ[ℂ] ℂ, e' ≠ 0 →
      ∀ (hr' : RationalEval k (twistAction π P.η) e')
        (hc' : CompactModuloCenter G k (twistAction π P.η) e')
        (hu' : Cuspidal G k (twistAction π P.η) e'),
      CuspConclusion I J P.Λ hr' hc' hu' P.hz (cuspIn k I J P.Λ K₀) A ι C P.d
        (fun w => (Y w).place) fs (fun w => (Y w).order) := by
  obtain ⟨A,⟨hA,hfs,hP⟩,uniq⟩ := tensor_selection_consequence I J P Y K₀ hop periods R stable
    eqv cover ll de good axes laws support hi h0 hℓ
  refine ⟨A,⟨hA,hfs,?_⟩,?_⟩
  · intro fs hf e' hne hr' hc' hu'
    let P' : AllCopies.CopySetup k D π :=
      ⟨P.η,P.norm,P.d,P.Λ,P.discrete,P.hz,e',hne,hr',hc',hu'⟩
    obtain ⟨A',⟨hA',_,hP'⟩,_⟩ := AllCopies.tensor_selection_consequence I J P' Y K₀ hop periods
      R stable eqv cover ll de good axes laws support hi h0 hℓ
    have eA : A' = A := (cusp_glue k I J P.Λ K₀ _ (extension_compatible k I J P.Λ K₀ _ A hA)).unique hA' hA
    rw [← eA]
    exact hP' fs hf
  · rintro A' ⟨hA',hfs',hP'⟩
    exact uniq A' ⟨hA',hfs',fun fs hf => hP' fs hf P.e P.hne P.hr P.hc P.hu⟩
#print axioms every_copy_consequence

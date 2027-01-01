import CenterFamily133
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

def GlobalCenterReadings (fs : ∀ w, LeviFSAt C (Y w).place) : Prop :=
  ∀ w, CenterFamily (fs w) (Y w).centers

omit [IsTopologicalGroup G.group.adelic] in
theorem center_compatible (geom : ∀ w, LeviSeparation C (Y w).place) (hop : V1Open Y)
    (fs : ∀ w, LeviFSAt C (Y w).place) (hf : GlobalCenterReadings Y fs) :
    FSCompatible Y fs := by
  intro w
  refine ⟨(hf w).1,?_,fun Q h => hop w Q (FSAssignment.read _ _ _ _ (hf w).1 π h)⟩
  exact (assignment_reads_iff (fs w) (Y w).centers _ _ (geom w)
    (hf w).1 (hf w).2 π).mpr (Y w).assigned

theorem center_consequence (K₀ : BundleLevel G.group.adelic)
    (geom : ∀ w, LeviSeparation C (Y w).place) (hop : V1Open Y)
    (supply : ∀ w, SquareCenterSupply (Y w).centers)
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
      CuspConclusion I J P.Λ P.hr P.hc P.hu P.hz (cuspIn k I J P.Λ K₀) A ι C P.d
        (fun w => (Y w).place) fs (fun w => (Y w).order) := by
  have comp := ambient_compatible I J P.Λ _ R (level_action I J P.Λ R stable eqv)
  obtain ⟨A,hA,uniq⟩ := cusp_glue k I J P.Λ K₀ _ comp
  choose f hf using fun w => family_from_completion (Y w).centers (supply w)
  refine ⟨A,⟨hA,⟨f,hf⟩,?_⟩,fun A' h => uniq A' h.1⟩
  intro fs h
  have hfs := center_compatible Y geom hop fs h
  apply (cusp_equiv I J P.Λ P.hr P.hc P.hu P.hz _ A _ ι C P.d _ fs _
    (fun _ _ _ => rfl) hA).mpr
  exact fs_consequence I J P Y fs hfs R stable eqv cover ll de good axes laws support hi h0 hℓ

#print axioms center_consequence

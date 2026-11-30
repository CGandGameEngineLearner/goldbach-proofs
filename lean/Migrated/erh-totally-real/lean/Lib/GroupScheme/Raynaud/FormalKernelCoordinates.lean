import Lib.GroupScheme.Raynaud.KernelTangentCoordinates
import Lib.Shimura.AbelianScheme.FormalPoint
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! # Order scalars on the universal point of a marked integral chart -/

noncomputable section

namespace New.Raynaud

open AlgebraicGeometry CategoryTheory CommRingCat PointFn MvPowerSeries New.Variety

variable {R O ι : Type} [CommRing R] [IsLocalRing R] [CommRing O] [Fintype ι]
  {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj O A]
  {V : A.left.Opens} {z : ι → Γ(A.left,V)} {m : O → Matrix ι ι R}

omit [Fintype ι] in
private theorem restrict_chart {X S : Scheme} {f : X ⟶ S} {U V : X.Opens} {z : ι → Γ(X,V)}
    (h : IsEtaleChart f V z) (i : U ≤ V) :
    IsEtaleChart f U (fun k ↦ X.presheaf.map (homOfLE i).op (z k)) := by
  intro C D ψ sq t x l hx base coord
  have read {B : CommRingCat} {v : Spec B ⟶ X} (hv : LandsIn v U) (k : ι) :=
    ofSection_map (z k) (homOfLE i).op hv
  have hc : ψ ∘ l = (fun s ↦ ofSection s D x) ∘ z :=
    funext fun k ↦ (congrFun coord k).trans (read hx k)
  obtain ⟨y,⟨red,values⟩,unique⟩ := h x l (hx.mono i) base hc
  have hy : LandsIn y.left U := sq.landsIn_of_comp (red ▸ hx)
  refine ⟨y,⟨red,funext fun k ↦ (read hy k).trans (congrFun values k)⟩,?_⟩
  intro v hv
  have hU : LandsIn v.left U := sq.landsIn_of_comp (hv.1 ▸ hx)
  exact unique v ⟨hv.1,funext fun k ↦ (read hU k).symm.trans (congrFun hv.2 k)⟩

/-- The constant-term map on the series test algebra. -/
def seriesOrigin : MvPowerSeries ι R →ₐ[R] R :=
  ⟨constantCoeff,fun r ↦ constantCoeff_C r⟩

omit [Fintype ι] in
private theorem lands_of_origin {X : Scheme} {U : X.Opens} {y : Spec (CommRingCat.of (MvPowerSeries ι R)) ⟶ X}
    (h : LandsIn (Spec.map (ofHom (constantCoeff (σ := ι) (R := R))) ≫ y) U) : LandsIn y U := by
  have : IsLocalHom (ofHom (constantCoeff (σ := ι) (R := R))).hom :=
    ⟨fun _ unit ↦ MvPowerSeries.isUnit_iff_constantCoeff.mpr unit⟩
  rw [landsIn_iff_mem] at h ⊢
  exact (Spec_closedPoint (f := ofHom (constantCoeff (σ := ι) (R := R)))) ▸ h

omit [Fintype ι] in
/-- An étale chart separates two power-series points over a local coefficient
ring with the same constant point. The chart may be larger than affine. -/
theorem eq_of_formal_chart_values {J : Type} {B : CommRingCat} {X : Scheme}
    {f : X ⟶ Spec B} {V : X.Opens} {z : J → Γ(X,V)} (et : IsEtaleChart f V z)
    {b : B ⟶ CommRingCat.of R} {o : Spec (CommRingCat.of R) ⟶ X} (base : o ≫ f = Spec.map b)
    (land : LandsIn o V) {x y : Spec (CommRingCat.of (MvPowerSeries ι R)) ⟶ X}
    (bx : x ≫ f = Spec.map (b ≫ ofHom C)) (by' : y ≫ f = Spec.map (b ≫ ofHom C))
    (ox : Spec.map (ofHom (constantCoeff (σ := ι) (R := R))) ≫ x = o)
    (oy : Spec.map (ofHom (constantCoeff (σ := ι) (R := R))) ≫ y = o)
    (coords : ∀ j, ofSection (z j) _ x = ofSection (z j) _ y) : x = y := by
  obtain ⟨U,aff,mem,inc⟩ := exists_isAffineOpen_mem_and_subset (x := o (IsLocalRing.closedPoint R))
    (U := V) (landsIn_iff_mem.mp land)
  have lu : LandsIn o U := landsIn_iff_mem.mpr mem
  have lx : LandsIn x U := lands_of_origin (ox ▸ lu)
  have ly : LandsIn y U := lands_of_origin (oy ▸ lu)
  let t j := X.presheaf.map (homOfLE inc).op (z j)
  have e (j : J) : ofSection (t j) _ x = ofSection (t j) _ y :=
    (ofSection_map (z j) (homOfLE inc).op lx).trans ((coords j).trans (ofSection_map (z j) (homOfLE inc).op ly).symm)
  obtain ⟨_,_,uniq⟩ := existsUnique_formalPoint_of_coords aff (restrict_chart et inc) base lu
    (fun j ↦ ofSection (t j) _ x) fun j ↦ by
      rw [← ox]
      exact (isRegularOn_ofSection (t j) (ofHom (constantCoeff (σ := ι) (R := R))) x lx).symm
  exact (uniq _ ⟨bx,lx,fun _ ↦ rfl,ox⟩).trans (uniq _ ⟨by',ly,fun j ↦ (e j).symm,oy⟩).symm

/-- Centred expansions of the chart coordinates on a series-valued point. -/
def parameterValue (z : ι → Γ(A.left,V)) (y : specOver R (MvPowerSeries ι R) ⟶ A) (i : ι) :
    MvPowerSeries ι R :=
  ofSection (z i) _ y.left - C (ofSection (z i) _ (0 : specOver R R ⟶ A).left)

/-- On the universal point of the given chart, every order scalar acts by
substitution of its actual centred coordinate expansions. -/
def IsFormalScalarChart (z : ι → Γ(A.left,V)) (Y : specOver R (MvPowerSeries ι R) ⟶ A) : Prop :=
  LandsIn Y.left V ∧ specOver.map (seriesOrigin (ι := ι) (R := R)) ≫ Y = 0 ∧
    (∀ i, parameterValue z Y i = X i) ∧
    ∀ a : O, ∃ h : HasSubst (parameterValue z (a • Y)),
      specOver.map (substAlgHom (R := R) h) ≫ Y = a • Y

omit [Fintype ι] [IsLocalRing R] [AddObj A] in
private theorem value_at_origin {U : A.left.Opens} (t : Γ(A.left,U))
    {v : specOver R (MvPowerSeries ι R) ⟶ A} (lv : LandsIn v.left U)
    {o : specOver R R ⟶ A} (rv : specOver.map (seriesOrigin (ι := ι) (R := R)) ≫ v = o) :
    constantCoeff (ofSection t _ v.left) = ofSection t _ o.left := by
  have hv : Spec.map (ofHom (constantCoeff (σ := ι) (R := R))) ≫ v.left = o.left :=
    congrArg CommaMorphism.left rv
  have e := isRegularOn_ofSection t (ofHom (constantCoeff (σ := ι) (R := R))) v.left lv
  rw [hv] at e
  exact e.symm

/-- The action of every order scalar on the formal disk of an étale chart
at the integral identity. The construction uses the chart itself and is
independent of any linearization of the action. -/
theorem exists_formalScalarChart_of_etale (chart : IsEtaleChart A.hom V z)
    (inV : LandsIn (0 : specOver R R ⟶ A).left V) :
    ∃ Y, IsFormalScalarChart (O := O) z Y := by
  let origin : specOver R R ⟶ A := 0
  obtain ⟨U,aff,mem,i⟩ := exists_isAffineOpen_mem_and_subset (x := origin.left (IsLocalRing.closedPoint R))
    (U := V) (landsIn_iff_mem.mp inV)
  have inU : LandsIn origin.left U := landsIn_iff_mem.mpr mem
  let u k := A.left.presheaf.map (homOfLE i).op (z k)
  have et : IsEtaleChart A.hom U u := restrict_chart chart i
  obtain ⟨Y₀,⟨base,land,read,red⟩,_⟩ := existsUnique_formalPoint aff et
    (b := ofHom (algebraMap R R)) origin.w inU
  let Y : specOver R (MvPowerSeries ι R) ⟶ A := Over.homMk Y₀ base
  have hy : specOver.map (seriesOrigin (ι := ι) (R := R)) ≫ Y = origin := Over.OverMorphism.ext red
  have via (k : ι) {B : CommRingCat} {y : Spec B ⟶ A.left} (h : LandsIn y U) :
      ofSection (u k) _ y = ofSection (z k) _ y := ofSection_map _ _ h
  have coord (k : ι) : ofSection (z k) _ Y.left = C (ofSection (z k) _ origin.left) + X k :=
    (via k land).symm.trans ((read k).trans (congrArg (fun r : R ↦ C r + X k) (via k inU)))
  refine ⟨Y,land.mono i,hy,fun k ↦ by simp [parameterValue,coord,origin],fun a ↦ ?_⟩
  let v := a • Y
  have rv : specOver.map (seriesOrigin (ι := ι) (R := R)) ≫ v = origin := by
    simp only [v,ModuleObj.comp_smul,hy,origin,smul_zero]
  have lv : LandsIn v.left U := lands_of_origin (by
    change LandsIn (specOver.map (seriesOrigin (ι := ι) (R := R)) ≫ v).left U
    rwa [rv])
  let T := parameterValue z v
  have ct (k : ι) : constantCoeff (T k) = 0 := by
    change constantCoeff (ofSection (z k) _ v.left - C (ofSection (z k) _ origin.left)) = 0
    rw [map_sub,constantCoeff_C,sub_eq_zero]
    exact value_at_origin (z k) (lv.mono i) rv
  have subst := hasSubst_of_constantCoeff_zero ct
  let ρ := substAlgHom (R := R) subst
  have reduction : (seriesOrigin (ι := ι) (R := R)).comp ρ = seriesOrigin := by
    ext1 F
    have zero := constantCoeff_subst_eq_zero subst ct (f := F - C (constantCoeff F)) (by simp)
    change constantCoeff (ρ F) = constantCoeff F
    dsimp only [ρ]
    rw [substAlgHom_apply]
    rwa [subst_sub subst,subst_C,map_sub,constantCoeff_C,sub_eq_zero] at zero
  have ry : specOver.map (seriesOrigin (ι := ι) (R := R)) ≫ (specOver.map ρ ≫ Y) = origin := by
    rw [← Category.assoc,specOver.map_comp,reduction,hy]
  obtain ⟨_,_,unique⟩ := existsUnique_formalPoint_of_coords aff et
    (b := ofHom (algebraMap R R)) origin.w inU (fun k ↦ ofSection (u k) _ v.left)
    (fun k ↦ value_at_origin (u k) lv rv)
  refine ⟨subst,Over.OverMorphism.ext ((unique _ ⟨(specOver.map ρ ≫ Y).w,land.comp _,?_,congrArg CommaMorphism.left ry⟩).trans
    (unique _ ⟨v.w,lv,fun k ↦ rfl,congrArg CommaMorphism.left rv⟩).symm)⟩
  intro k
  change ofSection (u k) _ (Spec.map (ofHom ρ.toRingHom) ≫ Y.left) = ofSection (u k) _ v.left
  have ly : LandsIn Y.left U := land
  rw [via k (ly.comp (Spec.map (ofHom ρ.toRingHom))),via k lv,isRegularOn_ofSection (z k) (ofHom ρ.toRingHom) Y.left (ly.mono i)]
  change ρ (ofSection (z k) _ Y.left) = _
  rw [coord]
  change ρ (C (ofSection (z k) _ origin.left) + X k) = _
  rw [map_add,show ρ (C (ofSection (z k) _ origin.left)) = _ from ρ.commutes _]
  simp [ρ,substAlgHom_apply,subst_X subst,T,parameterValue,origin,← c_eq_algebraMap]

/-- The scalar chart at the marked Lie chart. -/
theorem exists_formalScalarChart (chart : IsLieChart A (𝟙 _) V z m) :
    ∃ Y, IsFormalScalarChart (O := O) z Y :=
  exists_formalScalarChart_of_etale chart.isEtaleChart (chart.zero_landsIn (φ := 𝟙 _) (by simp))

omit [IsLocalRing R] [Fintype ι] in
/-- Testing the formal coordinates against the closed kernel is precisely
annihilation by all the order scalars in the defining ideal. -/
theorem RepresentsIdealKernel.formalScalar_iff {B : CommAlgCat R} {j : specOver R B ⟶ A} {I : Ideal O}
    (rep : RepresentsIdealKernel I j) {Y : specOver R (MvPowerSeries ι R) ⟶ A}
    (h : IsFormalScalarChart (O := O) z Y) {D : Type} [CommRing D] [Algebra R D]
    (q : MvPowerSeries ι R →ₐ[R] D) :
    (∃ x, x ≫ j = specOver.map q ≫ Y) ↔
      ∀ a ∈ I, specOver.map (q.comp (substAlgHom (R := R) (h.2.2.2 a).choose)) ≫ Y = 0 := by
  rw [rep (specOver.map q ≫ Y),Submodule.mem_torsionBySet_iff]
  have eval (a : O) : specOver.map (q.comp (substAlgHom (R := R) (h.2.2.2 a).choose)) ≫ Y =
      a • (specOver.map q ≫ Y) := by
    rw [← specOver.map_comp,Category.assoc,(h.2.2.2 a).choose_spec,ModuleObj.comp_smul]
  constructor
  · intro killed a ha
    exact (eval a).trans (killed ⟨a,ha⟩)
  · intro killed a
    exact (eval a.val).symm.trans (killed a.val a.property)

/-- The ambient coordinates and the ideal-kernel test refer to the same
immersion, for every coefficient algebra and every evaluation of the series. -/
def HasFormalKernelCoordinates (I : Ideal O) {B : CommAlgCat R} (j : specOver R B ⟶ A)
    (z : ι → Γ(A.left,V)) : Prop :=
  ∃ (Y : specOver R (MvPowerSeries ι R) ⟶ A) (h : IsFormalScalarChart (O := O) z Y),
    ∀ (D : Type) [CommRing D] [Algebra R D] (q : MvPowerSeries ι R →ₐ[R] D),
      (∃ x, x ≫ j = specOver.map q ≫ Y) ↔
        ∀ a ∈ I, specOver.map (q.comp (substAlgHom (R := R) (h.2.2.2 a).choose)) ≫ Y = 0

theorem RepresentsIdealKernel.hasFormalKernelCoordinates {B : CommAlgCat R}
    {j : specOver R B ⟶ A} {I : Ideal O} (rep : RepresentsIdealKernel I j)
    (chart : IsLieChart A (𝟙 _) V z m) : HasFormalKernelCoordinates I j z := by
  obtain ⟨Y,h⟩ := exists_formalScalarChart chart
  exact ⟨Y,h,fun _ _ _ q ↦ rep.formalScalar_iff h q⟩

end New.Raynaud

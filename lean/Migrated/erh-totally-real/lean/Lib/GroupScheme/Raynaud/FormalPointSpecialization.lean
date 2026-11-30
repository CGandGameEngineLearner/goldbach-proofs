import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Lib.GroupScheme.Raynaud.FormalKernelCoordinates
import Lib.GroupScheme.Raynaud.CartierCharacterSeries
import Mathlib.RingTheory.AdicCompletion.RingHom

/-! # Specializing the marked formal chart at torsion points -/

noncomputable section

namespace New.Raynaud

open AlgebraicGeometry CategoryTheory CommRingCat PointFn New.Variety MvPowerSeries

section Lifts

variable {R D ι : Type} [CommRing R] [CommRing D] [Algebra R D]
    {A : Over (Spec (CommRingCat.of R))} {U : A.left.Opens} {z : ι → Γ(A.left,U)}

private theorem section_pull {B : Type} [CommRing B] [Algebra R B] (f : D →ₐ[R] B)
    (t : Γ(A.left,U)) {y : specOver R D ⟶ A} (hy : LandsIn y.left U) :
    ofSection t _ (specOver.map f ≫ y).left = f (ofSection t _ y.left) :=
  isRegularOn_ofSection t (ofHom f.toRingHom) y.left hy

/-- Two lifts with the same coordinates and the same reduction through a
square-zero quotient are equal. Both points lie in the specified chart. -/
private theorem same_square_lift {B : Type} [CommRing B] [Algebra R B]
    (q : D →ₐ[R] B) [IsSqZeroExt (ofHom q.toRingHom)] (chart : IsEtaleChart A.hom U z)
    {x y : specOver R D ⟶ A} (hx : LandsIn x.left U)
    (red : specOver.map q ≫ x = specOver.map q ≫ y)
    (coords : ∀ i, ofSection (z i) _ x.left = ofSection (z i) _ y.left) : x = y := by
  let b := specOver.map q ≫ x
  let l i := ofSection (z i) _ x.left
  have hb : b.left ≫ A.hom = Spec.map (ofHom q.toRingHom) ≫ (specOver R D).hom :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) x.w)
  obtain ⟨_,_,uniq⟩ := chart (ψ := ofHom q.toRingHom) (t := (specOver R D).hom) b.left l (hx.comp _) hb (by
    funext i
    exact (section_pull q (z i) hx).symm)
  exact (uniq x ⟨rfl,rfl⟩).trans (uniq y ⟨(congrArg CommaMorphism.left red).symm,funext fun i ↦ (coords i).symm⟩).symm

/-- Equality of coordinate values on an étale chart propagates an equality
modulo I through every nilpotent thickening cut out by I. -/
theorem eq_of_chart_nilpotent (chart : IsEtaleChart A.hom U z)
    {x y : specOver R D ⟶ A} (hx : LandsIn x.left U) (hy : LandsIn y.left U)
    (I : Ideal D) (nil : IsNilpotent I)
    (red : specOver.map (Ideal.Quotient.mkₐ R I) ≫ x = specOver.map (Ideal.Quotient.mkₐ R I) ≫ y)
    (coords : ∀ i, ofSection (z i) _ x.left = ofSection (z i) _ y.left) : x = y := by
  have square (J : Ideal D)
      (e : specOver.map (Ideal.Quotient.mkₐ R J) ≫ x = specOver.map (Ideal.Quotient.mkₐ R J) ≫ y) :
      specOver.map (Ideal.Quotient.mkₐ R (J*J)) ≫ x = specOver.map (Ideal.Quotient.mkₐ R (J*J)) ≫ y := by
    let π := Ideal.Quotient.mkₐ R (J*J)
    let t := Ideal.Quotient.factorₐ R (Ideal.mul_le_right (I := J) (J := J))
    let : IsSqZeroExt (ofHom t.toRingHom) := by
      refine ⟨Ideal.Quotient.factor_surjective (Ideal.mul_le_right (I := J) (J := J)),fun {a b} ↦ ?_⟩
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
      change Ideal.Quotient.mk J a = 0 → Ideal.Quotient.mk J b = 0 → _
      intro ha hb
      exact (map_mul (Ideal.Quotient.mk (J*J)) a b).symm.trans
        (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul (Ideal.Quotient.eq_zero_iff_mem.mp ha)
          (Ideal.Quotient.eq_zero_iff_mem.mp hb)))
    refine same_square_lift (x := specOver.map π ≫ x) (y := specOver.map π ≫ y)
      t chart (hx.comp (specOver.map π).left) ?_ ?_
    · rw [← Category.assoc,← Category.assoc,specOver.map_comp]
      exact e
    · intro i
      exact (section_pull π (z i) hx).trans ((congrArg π (coords i)).trans (section_pull π (z i) hy).symm)
  obtain ⟨m,hm⟩ := nil
  have aux (n : ℕ) (J : Ideal D) (hn : J ^ (2 ^ n) = ⊥)
      (e : specOver.map (Ideal.Quotient.mkₐ R J) ≫ x = specOver.map (Ideal.Quotient.mkₐ R J) ≫ y) : x = y := by
    induction n generalizing J with
    | zero =>
      have bot : J = ⊥ := by simpa using hn
      subst J
      let t : D ⧸ (⊥ : Ideal D) →ₐ[R] D := Ideal.Quotient.liftₐ _ (AlgHom.id R D) (by simp)
      have eq : t.comp (Ideal.Quotient.mkₐ R (⊥ : Ideal D)) = AlgHom.id R D := by ext; rfl
      simpa only [← Category.assoc,specOver.map_comp,eq,specOver.map_id,Category.id_comp] using
        congrArg (specOver.map t ≫ ·) e
    | succ n ih =>
      apply ih (J*J) _ (square J e)
      rwa [← sq,← pow_mul,← pow_succ']
  exact aux m I (pow_eq_zero_of_le (Nat.lt_two_pow_self.le) hm) red

end Lifts

section Evaluation

variable {R D ι : Type} [CommRing R] [CommRing D] [Algebra R D] [Fintype ι]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] {U : A.left.Opens} {z : ι → Γ(A.left,U)}

/-- Nilpotent values of all the parameters determine an evaluation of the
series algebra, also when the coefficient ring is nonreduced. -/
private theorem exists_nilpotent_evaluation (v : ι → D) (h : ∀ i, IsNilpotent (v i)) :
    ∃ q : MvPowerSeries ι R →ₐ[R] D, ∀ i : ι, q (X i) = v i := by
  let t i := C (σ := ι) (v i)
  have hs : HasSubst t := hasSubst_of_constantCoeff_nilpotent fun i ↦ by simpa [t] using h i
  let e := ((constantCoeff (σ := ι) (R := D)).comp (substAlgHom (R := D) hs).toRingHom).comp
    (map (σ := ι) (algebraMap R D))
  let q : MvPowerSeries ι R →ₐ[R] D := ⟨e,fun x ↦ by
    change constantCoeff ((substAlgHom hs) (map (algebraMap R D) (C x))) = _
    rw [map_C,substAlgHom_apply,subst_C,constantCoeff_C]⟩
  refine ⟨q,fun i ↦ ?_⟩
  change constantCoeff ((substAlgHom hs) (map (algebraMap R D) (X i))) = v i
  rw [map_X,substAlgHom_apply,subst_X hs]
  exact constantCoeff_C _

open TrivSqZeroExt CartierTorsionTower in
/-- Every tangent vector over a characteristic-p coefficient algebra gives a
dual-number reading of the second mixed jet. On centred series its value is
the differential applied to that very vector. -/
theorem exists_firstOrderReading (p : ℕ) (hp : (p : D) = 0) (v : ι → D) :
    ∃ e : MvPowerSeries ι R →ₐ[R] TrivSqZeroExt D D,
      (∀ i, e (X i) = inr (v i)) ∧
      (∀ F ∈ jetIdeal (Ideal.span {(p : R)}) 2, e F = 0) ∧
      ∀ F, constantCoeff F = 0 →
        e F = inr (∑ i, algebraMap R D (coeff (Finsupp.single i 1) F) * v i) := by
  let J := kerIdeal D D
  obtain ⟨e,he⟩ := exists_nilpotent_evaluation (R := R)
    (fun i ↦ (inr (v i) : TrivSqZeroExt D D)) (fun i ↦ ⟨2,by rw [sq,inr_mul_inr]⟩)
  have hpJ : (p : TrivSqZeroExt D D) ∈ J := by
    change (fstHom D D D) (p : TrivSqZeroExt D D) = 0
    rw [map_natCast,hp]
  have kill := kills_second_jet p e.toRingHom J (kerIdeal_sq D D) hpJ
    (fun i ↦ show e (X i) ∈ J by rw [he]; rfl)
  refine ⟨e,he,kill,fun F hF ↦ ?_⟩
  rw [apply_eq_first_order _ _ kill,hF,map_zero,zero_add,inr_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he,algebraMap_eq_inl',inl_mul_inr,smul_eq_mul]

/-- Every point reducing to the origin through a nilpotent ideal is an
evaluation of the very same universal point, at its centred coordinates. -/
theorem exists_chart_evaluation {E : Type} [CommRing E] [Algebra R E] [Algebra E D] [IsScalarTower R E D]
    (chart : IsEtaleChart A.hom U z)
    {Y : specOver R (MvPowerSeries ι R) ⟶ A} (land : LandsIn Y.left U)
    (origin : specOver.map (seriesOrigin (R := R)) ≫ Y = 0)
    (parameters : ∀ i, parameterValue z Y i = X i)
    (y : specOver R D ⟶ A) (hy : LandsIn y.left U) (J : Ideal D) (nil : IsNilpotent J)
    (red : specOver.map (Ideal.Quotient.mkₐ R J) ≫ y = 0) :
    ∃ q : MvPowerSeries ι E →ₐ[E] D,
      let c := CartierTorsionTower.chartCoefficientMap (O := R) (D := E) (ι := ι)
      specOver.map ((q.restrictScalars R).comp c) ≫ Y = y ∧ ∀ i,
      q (X i) = ofSection (z i) _ y.left - algebraMap R D (ofSection (z i) _ (0 : specOver R R ⟶ A).left) ∧
      q (X i) ∈ J := by
  let o : specOver R R ⟶ A := 0
  have lo : LandsIn o.left U := by rw [show o = _ from origin.symm]; exact land.comp _
  let v i := ofSection (z i) _ y.left - algebraMap R D (ofSection (z i) _ o.left)
  let π := Ideal.Quotient.mkₐ R J
  let b := Algebra.ofId R (D ⧸ J)
  have same : specOver.map π ≫ y = specOver.map b ≫ o := by rw [red,comp_zero]
  have mem (i : ι) : v i ∈ J := by
    apply Ideal.Quotient.eq.mp
    have e := congrArg (fun x : specOver R (D ⧸ J) ⟶ A ↦ ofSection (z i) _ x.left) same
    exact (section_pull π (z i) hy).symm.trans (e.trans (section_pull b (z i) lo))
  obtain ⟨n,hn⟩ := nil
  change J ^ n = ⊥ at hn
  obtain ⟨e,he⟩ := exists_nilpotent_evaluation (R := E) (D := D) v fun i ↦
    ⟨n,show v i ^ n ∈ (⊥ : Ideal D) by rw [← hn]; exact Ideal.pow_mem_pow (mem i) n⟩
  let c := CartierTorsionTower.chartCoefficientMap (O := R) (D := E) (ι := ι)
  let q := (e.restrictScalars R).comp c
  have hq (i : ι) : q (X i) = v i := by
    change e (map (algebraMap R E) (X i)) = _
    rw [map_X,he]
  have zeroX (i : ι) : (π.comp q) (X i) = 0 := by
    change Ideal.Quotient.mk J (q (X i)) = 0
    rw [hq]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem i)
  have fac : π.comp q = b.comp (seriesOrigin (R := R)) := by
    ext1 F
    exact (CartierTorsionTower.apply_eq_constant_of_variables_zero (π.comp q).toRingHom zeroX F).trans
      ((π.comp q).commutes (constantCoeff F))
  refine ⟨e,eq_of_chart_nilpotent (x := specOver.map q ≫ Y) chart (land.comp (specOver.map q).left)
    hy J ⟨n,hn⟩ ?_ ?_,fun i ↦ ⟨he i,he i ▸ mem i⟩⟩
  · rw [← Category.assoc,specOver.map_comp,fac,← specOver.map_comp,Category.assoc,origin,comp_zero,red]
  · intro i
    rw [section_pull q (z i) land]
    have u := congrArg q (parameters i)
    change q (ofSection (z i) _ Y.left - C (ofSection (z i) _ o.left)) = q (X i) at u
    rw [map_sub,show q (C (ofSection (z i) _ o.left)) = _ from q.commutes _,hq] at u
    exact (sub_left_inj).mp u

/-- An open containing a point modulo a proper ideal of a local ring
contains its lift. The closed point is in the image of that quotient. -/
theorem landsIn_of_quotient {D : Type} [CommRing D] [IsLocalRing D] {X : Scheme}
    (y : Spec (CommRingCat.of D) ⟶ X) {W : X.Opens} (J : Ideal D)
    (proper : J ≤ IsLocalRing.maximalIdeal D)
    (land : LandsIn (Spec.map (ofHom (Ideal.Quotient.mk J)) ≫ y) W) : LandsIn y W := by
  have image : IsLocalRing.closedPoint D ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk J)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,PrimeSpectrum.mem_zeroLocus,Ideal.mk_ker]
    exact proper
  obtain ⟨v,hv⟩ := image
  apply landsIn_iff_mem.mpr
  rw [← hv]
  exact land (show v ∈ (⊤ : (Spec (CommRingCat.of (D ⧸ J))).Opens) from trivial)

/-- A point reducing to the origin belongs to every open containing it. -/
theorem landsIn_of_quotient_zero [IsLocalRing D] (y : specOver R D ⟶ A)
    (J : Ideal D) (proper : J ≤ IsLocalRing.maximalIdeal D)
    (red : specOver.map (Ideal.Quotient.mkₐ R J) ≫ y = 0)
    (origin : LandsIn (0 : specOver R R ⟶ A).left U) : LandsIn y.left U := by
  apply landsIn_of_quotient y.left J proper
  change LandsIn (specOver.map (Ideal.Quotient.mkₐ R J) ≫ y).left U
  let b := Algebra.ofId R (D ⧸ J)
  rw [show specOver.map (Ideal.Quotient.mkₐ R J) ≫ y = specOver.map b ≫ (0 : specOver R R ⟶ A) by
    rw [red,comp_zero]]
  exact origin.comp _

omit [AddObj A] in
/-- Two points over an adically separated local ring are equal when all
their reductions agree. An affine neighborhood at the closed point suffices. -/
theorem eq_of_adic_reductions [IsLocalRing D] (I : Ideal D) [IsHausdorff I D]
    (proper : I ≤ IsLocalRing.maximalIdeal D)
    {x y : specOver R D ⟶ A}
    (red : ∀ n : ℕ, specOver.map (Ideal.Quotient.mkₐ R (I ^ n)) ≫ x =
      specOver.map (Ideal.Quotient.mkₐ R (I ^ n)) ≫ y) : x = y := by
  obtain ⟨W,aff,mem,_⟩ := exists_isAffineOpen_mem_and_subset (x := x.left (IsLocalRing.closedPoint D))
    (U := ⊤) (by trivial)
  have lx : LandsIn x.left W := landsIn_iff_mem.mpr mem
  have ly : LandsIn y.left W := by
    apply landsIn_of_quotient y.left (I ^ 1) (by rwa [pow_one])
    change LandsIn (specOver.map (Ideal.Quotient.mkₐ R (I ^ 1)) ≫ y).left W
    rw [← red 1]
    exact lx.comp _
  apply Over.OverMorphism.ext
  apply point_eq_of_ofSection_eq aff lx ly
  intro v
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  let q := Ideal.Quotient.mkₐ R (I ^ n)
  have eq := congrArg (fun h : specOver R (D ⧸ I ^ n) ⟶ A ↦ ofSection v _ h.left) (red n)
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact Ideal.Quotient.eq.mp ((section_pull q v lx).symm.trans (eq.trans (section_pull q v ly)))

omit [AddObj A] in
/-- On an affine neighborhood of a closed kernel, each coordinate-algebra
element lifts to a section with its prescribed values on every kernel point
landing in the neighborhood. -/
theorem exists_section_lift_of_closedImmersion {B : CommAlgCat R} (j : specOver R B ⟶ A)
    [IsClosedImmersion j.left] {W : A.left.Opens} (aff : IsAffineOpen W) (u : B) :
    ∃ h : Γ(A.left, W), ∀ (D : Type) [CommRing D] [Algebra R D] (f : B →ₐ[R] D),
      LandsIn (specOver.map f ≫ j).left W →
      ofSection h _ (specOver.map f ≫ j).left = f u := by
  let a := (Scheme.ΓSpecIso (CommRingCat.of B)).inv u
  let i := (homOfLE (show j.left ⁻¹ᵁ W ≤ ⊤ from le_top)).op
  obtain ⟨h, hh⟩ := j.left.app_surjective W aff ((specOver R B).left.presheaf.map i a)
  refine ⟨h, fun D _ _ f land ↦ ?_⟩
  have pre : LandsIn (specOver.map f).left (j.left ⁻¹ᵁ W) := landsIn_preimage.mpr land
  change ofSection h _ ((specOver.map f).left ≫ j.left) = _
  rw [← ofSection_appLE j.left le_rfl h pre, j.left.appLE_eq_app, hh]
  exact (ofSection_map a i pre).trans (ofSection_ΓSpecIso_inv (ofHom f.toRingHom) u)

end Evaluation

section Scalar

variable {R O D ι : Type} [CommRing R] [CommRing O] [CommRing D] [Algebra R D]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj O A]
    {U : A.left.Opens} {z : ι → Γ(A.left,U)} {B : CommAlgCat R}
    {j : specOver R B ⟶ A} {I : Ideal O}

/-- At every evaluation of the universal chart which factors through the
prime kernel, all centred expansions of each defining scalar vanish. -/
theorem RepresentsIdealKernel.scalar_parameters_vanish (rep : RepresentsIdealKernel I j)
    {Y : specOver R (MvPowerSeries ι R) ⟶ A} (hY : IsFormalScalarChart (O := O) z Y)
    (q : MvPowerSeries ι R →ₐ[R] D) (inKer : ∃ x, x ≫ j = specOver.map q ≫ Y)
    {a : O} (ha : a ∈ I) (i : ι) : q (parameterValue z (a • Y) i) = 0 := by
  let o : specOver R R ⟶ A := 0
  let b := Algebra.ofId R D
  have land : LandsIn (a • Y).left U := by
    rw [← (hY.2.2.2 a).choose_spec]
    exact hY.1.comp _
  have lo : LandsIn o.left U := by
    rw [show o = specOver.map (seriesOrigin (R := R)) ≫ Y from hY.2.1.symm]
    exact hY.1.comp _
  have killed := (Submodule.mem_torsionBySet_iff _ _).mp ((rep _).mp inKer) ⟨a,ha⟩
  have eq : specOver.map q ≫ (a • Y) = specOver.map b ≫ o := by
    rw [ModuleObj.comp_smul,killed,comp_zero]
  have e := congrArg (fun v : specOver R D ⟶ A ↦ ofSection (z i) _ v.left) eq
  rw [section_pull q (z i) land,section_pull b (z i) lo] at e
  change q (ofSection (z i) _ (a • Y).left - C (ofSection (z i) _ o.left)) = 0
  rw [map_sub,sub_eq_zero]
  exact e.trans (q.commutes _).symm

/-- Every fundamental kernel generator has a lift on one affine neighborhood
of the origin. On the universal point this is an actual integral series.
Its scalar translates at every kernel point read its augmentation. -/
theorem RepresentsIdealKernel.exists_function_series [IsLocalRing R] (rep : RepresentsIdealKernel I j)
    [IsClosedImmersion j.left] [AddObj (specOver R B)] [IsAdditive j]
    {Y : specOver R (MvPowerSeries ι R) ⟶ A}
    (origin : specOver.map (seriesOrigin (R := R)) ≫ Y = 0)
    {κ : Type} (x : κ → B) (aug : ∀ k, affineCounit R B (x k) = 0) :
    ∃ (W : A.left.Opens) (h : κ → Γ(A.left,W)), IsAffineOpen W ∧
      (∀ k, MvPowerSeries.constantCoeff (ofSection (h k) _ Y.left) = 0) ∧
      ∀ (E : Type) [CommRing E] [Algebra R E] (f : B →ₐ[R] E)
        (q : MvPowerSeries ι R →ₐ[R] E), specOver.map q ≫ Y = specOver.map f ≫ j →
        (∀ k, q (ofSection (h k) _ Y.left) = f (x k)) ∧
        ∀ a ∈ I, ∀ k, q (ofSection (h k) _ (a • Y).left) = 0 := by
  let o : specOver R R ⟶ A := 0
  obtain ⟨W,aff,mem,_⟩ := exists_isAffineOpen_mem_and_subset (x := o.left (IsLocalRing.closedPoint R))
    (U := ⊤) (by trivial)
  have lo : LandsIn o.left W := landsIn_iff_mem.mpr mem
  have lift {y : specOver R (MvPowerSeries ι R) ⟶ A}
      (red : specOver.map (seriesOrigin (R := R)) ≫ y = o) : LandsIn y.left W := by
    let g := ofHom (MvPowerSeries.constantCoeff (σ := ι) (R := R))
    have : IsLocalHom g.hom := ⟨fun _ unit ↦ MvPowerSeries.isUnit_iff_constantCoeff.mpr unit⟩
    have loc : LandsIn (specOver.map (seriesOrigin (R := R)) ≫ y).left W := red ▸ lo
    rw [landsIn_iff_mem] at loc ⊢
    exact (Spec_closedPoint (f := g)) ▸ loc
  have ly := lift origin
  have la (a : O) : LandsIn (a • Y).left W := lift (by rw [ModuleObj.comp_smul,origin,smul_zero])
  choose h hh using fun k ↦ exists_section_lift_of_closedImmersion j aff (x k)
  have atZero (k : κ) : ofSection (h k) _ o.left = 0 := by
    have base : specOver.map (affineCounit R B) ≫ j = o := by rw [spec_affineCounit]; simp [o]
    exact (congrArg (fun y : specOver R R ⟶ A ↦ ofSection (h k) _ y.left) base.symm).trans
      ((hh k R (affineCounit R B) (base ▸ lo)).trans (aug k))
  refine ⟨W,h,aff,fun k ↦ ?_,fun E _ _ f q eq ↦ ⟨fun k ↦ ?_,fun a ha k ↦ ?_⟩⟩
  · exact (section_pull (seriesOrigin (R := R)) (h k) ly).symm.trans
      ((congrArg (fun y : specOver R R ⟶ A ↦ ofSection (h k) _ y.left) origin).trans (atZero k))
  · exact (section_pull q (h k) ly).symm.trans
      ((congrArg (fun y : specOver R E ⟶ A ↦ ofSection (h k) _ y.left) eq).trans
        (hh k E f (eq ▸ ly.comp _)))
  · have killed := (Submodule.mem_torsionBySet_iff _ _).mp
        ((rep _).mp ⟨specOver.map f, eq.symm⟩) ⟨a,ha⟩
    let b := Algebra.ofId R E
    have zero : specOver.map q ≫ (a • Y) = specOver.map b ≫ o := by
      rw [ModuleObj.comp_smul,killed,show o = 0 from rfl,comp_zero]
    rw [← section_pull q (h k) (la a),zero,section_pull b (h k) lo,atZero,map_zero]

end Scalar

namespace CartierTorsionTower

variable {K : Type} [Field K] {O : ValuationSubring K} {S : Type} [CommRing S]
    {A : Over (Spec (CommRingCat.of O))} [AddObj A] [ModuleObj S A]
    {p : ℕ} {Ψ : AddChar (specOver O K ⟶ A) K} (T : CartierTorsionTower (S := S) O A p Ψ)
    {E ι : Type} [CommRing E] [Algebra O E] [Fintype ι]
    {U : A.left.Opens} {z : ι → Γ(A.left,U)} {Y : specOver O (MvPowerSeries ι O) ⟶ A}
    {B : CommAlgCat O} {I : Ideal S} {j : specOver O B ⟶ A} {k : ℕ}

/-- Every infinitesimal point of the selected kernel admits one evaluation
which reads its finite Cartier character and kills every defining scalar.
All coordinates are read on the given ambient chart. -/
def ReadsKernelOnChart (Y : specOver O (MvPowerSeries ι O) ⟶ A)
    (z : ι → Γ(A.left,U)) (t : T.ring k →ₐ[O] B) (j : specOver O B ⟶ A)
    (I : Ideal S) (F : MvPowerSeries ι E) : Prop :=
  ∀ (D : Type) [CommRing D] [Algebra O D] [Algebra E D] [IsScalarTower O E D]
    (f : B →ₐ[O] D) (J : Ideal D), IsNilpotent J → IsNilpotent (p : D) →
    specOver.map (Ideal.Quotient.mkₐ O J) ≫ (specOver.map f ≫ j) = 0 →
    ∃ e : MvPowerSeries ι E →ₐ[E] D,
      let q := (e.restrictScalars O).comp (chartCoefficientMap (ι := ι))
      specOver.map q ≫ Y = specOver.map f ≫ j ∧ e F = f (t (T.character k)) ∧
      (∀ i, e (X i) = ofSection (z i) _ (specOver.map f ≫ j).left -
        algebraMap O D (ofSection (z i) _ (0 : specOver O O ⟶ A).left) ∧ e (X i) ∈ J) ∧
      ∀ a ∈ I, ∀ i, q (parameterValue z (a • Y) i) = 0

theorem readsKernelOnChart (rep : RepresentsIdealKernel I j) (t : T.ring k →ₐ[O] B)
    (ht : specOver.map t ≫ T.inclusion k = j) (chart : IsEtaleChart A.hom U z)
    (hY : IsFormalScalarChart (O := S) z Y) {F : MvPowerSeries ι E}
    (hF : T.RepresentsCharacterSeries (specOver.map (chartCoefficientMap (D := E)) ≫ Y) F) :
    T.ReadsKernelOnChart Y z t j I F := by
  intro D _ _ _ _ f J nil hp red
  let y := specOver.map f ≫ j
  let π := Ideal.Quotient.mkₐ O J
  let b := Algebra.ofId O (D ⧸ J)
  have origin : LandsIn (0 : specOver O O ⟶ A).left U := by
    rw [← hY.2.1]
    exact hY.1.comp _
  have redus : LandsIn (specOver.map π ≫ y).left U := by
    rw [show specOver.map π ≫ y = specOver.map b ≫ (0 : specOver O O ⟶ A) by rw [red,comp_zero]]
    exact origin.comp _
  obtain ⟨n,hn⟩ := nil
  change J ^ n = ⊥ at hn
  have surj : Function.Surjective (PrimeSpectrum.comap (Ideal.Quotient.mk J)) := (PrimeSpectrum.isHomeomorph_comap (Ideal.Quotient.mk J)
    (fun x ↦ ⟨1, by simp [Ideal.Quotient.mk_surjective x]⟩) (fun x hx ↦
      ⟨n,show x ^ n ∈ (⊥ : Ideal D) by rw [← hn]; exact Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp hx) n⟩)).surjective
  have land : LandsIn y.left U := surj.forall.mpr redus
  obtain ⟨e,point,coord⟩ := exists_chart_evaluation (E := E) chart hY.1 hY.2.1 hY.2.2.1 y land J ⟨n,hn⟩ red
  let q := e.restrictScalars O
  have eq : specOver.map q ≫ (specOver.map (chartCoefficientMap (D := E)) ≫ Y) = y := by
    rw [← Category.assoc,specOver.map_comp]
    exact point
  have fac : specOver.map (f.comp t) ≫ T.inclusion k =
      specOver.map q ≫ (specOver.map (chartCoefficientMap (D := E)) ≫ Y) := by
    rw [eq,← specOver.map_comp,Category.assoc,ht]
  obtain ⟨a,ha⟩ := hp
  have bounded : ∃ m, jetIdeal (ι := ι) (Ideal.span {(p : E)}) m ≤ RingHom.ker q.toRingHom := by
    obtain ⟨m,hm⟩ := mixedJet_continuous p q.toRingHom (fun i ↦
      ⟨n,show e (X i) ^ n ∈ Ideal.span {(p : D)} by
        have zero : e (X i) ^ n ∈ (⊥ : Ideal D) := by rw [← hn]; exact Ideal.pow_mem_pow (coord i).2 n
        exact (bot_le : (⊥ : Ideal D) ≤ Ideal.span {(p : D)}) zero⟩) a
    rw [Ideal.span_singleton_pow,ha,Ideal.span_singleton_zero] at hm
    exact ⟨m,hm⟩
  obtain ⟨_,read⟩ := hF _ q bounded
  have ann : (p ^ k : ℕ) • T.inclusion k = 0 := by
    rw [← Nat.cast_smul_eq_nsmul S,Nat.cast_pow]
    simpa using (T.kernel k).comp_eq_zero
  have kill : (p ^ k : ℕ) • (specOver.map q ≫ (specOver.map (chartCoefficientMap (D := E)) ≫ Y)) = 0 := by
    rw [← fac,← comp_nsmul,ann,comp_zero]
  exact ⟨e,point,read.trans ((T.value_eq_at kill).trans (T.valueAt_of_factor kill (f.comp t) fac)),
    coord,fun a ha i ↦ rep.scalar_parameters_vanish hY _ ⟨specOver.map f,point.symm⟩ ha i⟩

/-- On a complete coefficient ring the evaluations on the nilpotent tests
glue to an integral evaluation. It reads the given geometric point at every
p-adic precision, and its Cartier and scalar readings are exact equalities. -/
theorem ReadsKernelOnChart.adic [IsAdicComplete (Ideal.span {(p : E)}) E]
    {F : MvPowerSeries ι E} {t : T.ring k →ₐ[O] B}
    (reads : T.ReadsKernelOnChart Y z t j I F) (f : B →ₐ[O] E)
    (land : LandsIn (specOver.map f ≫ j).left U)
    (origin : LandsIn (0 : specOver O O ⟶ A).left U)
    (N : Ideal E) (fg : N.FG) (small : N ≤ (Ideal.span {(p : E)}).radical)
    (zero : specOver.map (Ideal.Quotient.mkₐ O N) ≫ (specOver.map f ≫ j) = 0) :
    ∃ e : MvPowerSeries ι E →ₐ[E] E,
      let q := (e.restrictScalars O).comp (chartCoefficientMap (ι := ι))
      e F = f (t (T.character k)) ∧
      (∀ i, e (X i) = ofSection (z i) _ (specOver.map f ≫ j).left -
        algebraMap O E (ofSection (z i) _ (0 : specOver O O ⟶ A).left) ∧ e (X i) ∈ N) ∧
      (∀ a ∈ I, ∀ i, q (parameterValue z (a • Y) i) = 0) ∧
      ∀ n : ℕ, let π := Ideal.Quotient.mkₐ O (Ideal.span {(p : E)} ^ n)
               specOver.map (π.comp q) ≫ Y = specOver.map (π.comp f) ≫ j := by
  let P : Ideal E := Ideal.span {(p : E)}
  let π (n : ℕ) := Ideal.Quotient.mkₐ O (P ^ n)
  let J (n : ℕ) := N.map (Ideal.Quotient.mk (P ^ n))
  let v i := ofSection (z i) _ (specOver.map f ≫ j).left -
    algebraMap O E (ofSection (z i) _ (0 : specOver O O ⟶ A).left)
  obtain ⟨l,hl⟩ := Ideal.exists_pow_le_of_le_radical_of_fg small fg
  have nil (n : ℕ) : IsNilpotent (J n) := by
    refine ⟨l*n,?_⟩
    change (N.map (Ideal.Quotient.mk (P ^ n))) ^ (l*n) = ⊥
    rw [← Ideal.map_pow, pow_mul, ← le_bot_iff, ← Ideal.map_quotient_self (P ^ n)]
    exact Ideal.map_mono (Ideal.pow_right_mono hl n)
  have hp (n : ℕ) : IsNilpotent (p : E ⧸ P ^ n) := by
    refine ⟨n,?_⟩
    change Ideal.Quotient.mk (P ^ n) ((p : E) ^ n) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) n)
  have red (n : ℕ) : specOver.map (Ideal.Quotient.mkₐ O (J n)) ≫ (specOver.map ((π n).comp f) ≫ j) = 0 := by
    let r := Ideal.Quotient.mkₐ O (J n)
    let b := Ideal.Quotient.liftₐ N (r.comp (π n)) fun _ hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
    have eq : r.comp (π n) = b.comp (Ideal.Quotient.mkₐ O N) := by ext; rfl
    rw [← specOver.map_comp, Category.assoc, ← Category.assoc (specOver.map r), specOver.map_comp,
      eq, ← specOver.map_comp, Category.assoc, zero, comp_zero]
  choose u hu using fun n ↦ reads _ ((π n).comp f) (J n) (nil n) (hp n) (red n)
  have coord (n : ℕ) (i : ι) : u n (X i) = π n (v i) := by
    rw [(hu n).2.2.1 i |>.1,← specOver.map_comp,Category.assoc,section_pull (π n) (z i) land]
    rw [show v i = _ - _ from rfl, map_sub, (π n).commutes]
  have compat {m n : ℕ} (h : m ≤ n) :
      (Ideal.Quotient.factorₐ E (Ideal.pow_le_pow_right (I := P) h)).comp (u n) = u m := by
    symm
    apply algHom_ext_of_nilpotent_variables _ _ (J m) (nil m) (fun i ↦ ((hu m).2.2.1 i).2)
    intro i
    change u m (X i) = Ideal.Quotient.factorPow P h (u n (X i))
    rw [coord,coord]
    rfl
  let e := IsAdicComplete.liftAlgHom P u compat
  have atN (n : ℕ) (H : MvPowerSeries ι E) : π n (e H) = u n H :=
    IsAdicComplete.mk_liftAlgHom P u compat n H
  have extQ {a b : E} (h : ∀ n, π n a = π n b) : a = b := by
    apply (IsHausdorff.eq_iff_smodEq (I := P)).mpr
    intro n
    rw [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top]
    exact Ideal.Quotient.eq.mp (h n)
  let c := chartCoefficientMap (O := O) (D := E) (ι := ι)
  let q := (e.restrictScalars O).comp c
  have value (i : ι) : e (X i) = v i := extQ (fun n ↦ (atN n (X i)).trans (coord n i))
  refine ⟨e,extQ (fun n ↦ (atN n F).trans (hu n).2.1),
    ?_,?_,?_⟩
  · intro i
    refine ⟨value i, value i ▸ ?_⟩
    apply Ideal.Quotient.eq.mp
    let b := Algebra.ofId O (E ⧸ N)
    have same : specOver.map (Ideal.Quotient.mkₐ O N) ≫ (specOver.map f ≫ j) =
        specOver.map b ≫ (0 : specOver O O ⟶ A) := by rw [zero,comp_zero]
    have eq := congrArg (fun y : specOver O (E ⧸ N) ⟶ A ↦ ofSection (z i) _ y.left) same
    exact (section_pull (Ideal.Quotient.mkₐ O N) (z i) land).symm.trans
      (eq.trans (section_pull b (z i) origin))
  · intro a ha i
    apply extQ
    intro n
    exact (atN n _).trans (((hu n).2.2.2 a ha i).trans (map_zero (π n)).symm)
  · intro n
    have eq : (π n).comp q = ((u n).restrictScalars O).comp c :=
      AlgHom.ext fun H ↦ atN n (c H)
    exact (congrArg (fun g ↦ specOver.map g ≫ Y) eq).trans (hu n).1

/-- A complete coefficient extension gives one normalized series on each
marked chart. Its values and the scalar equations use the same kernel point. -/
def HasKernelCharacterCharts (E : Type) [CommRing E] [Algebra O E]
    (t : T.ring k →ₐ[O] B) (j : specOver O B ⟶ A) (I : Ideal S) : Prop :=
  ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left,U)),
    IsEtaleChart A.hom U z → ∀ Y : specOver O (MvPowerSeries ι O) ⟶ A,
    IsFormalScalarChart (O := S) z Y → ∃! F : MvPowerSeries ι E,
      constantCoeff F = 1 ∧ T.RepresentsCharacterSeries (specOver.map (chartCoefficientMap (D := E)) ≫ Y) F ∧
      T.ReadsKernelOnChart Y z t j I F

theorem hasKernelCharacterCharts [IsAdicComplete (Ideal.span {(p : E)}) E] {g : ℕ}
    (dim : SmoothOfRelativeDimension g A.hom) (rep : RepresentsIdealKernel I j)
    (t : T.ring k →ₐ[O] B) (ht : specOver.map t ≫ T.inclusion k = j) :
    T.HasKernelCharacterCharts E t j I := by
  intro ι _ U z et Y hY
  obtain ⟨F,hF,unique⟩ := T.existsUnique_characterSeries_on_chart (D := E) dim Y hY.2.1
  exact ⟨F,⟨hF.1,hF.2,T.readsKernelOnChart rep t ht et hY hF.2⟩,fun G hG ↦ unique G ⟨hG.1,hG.2.1⟩⟩

end CartierTorsionTower

end New.Raynaud

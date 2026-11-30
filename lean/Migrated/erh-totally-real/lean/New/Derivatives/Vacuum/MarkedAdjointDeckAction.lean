import New.Derivatives.Vacuum.MarkedUniversalDeckSection
import New.Reduction.PhysicalCMModel
import New.Derivatives.Vacuum.MarkedIntegralLevelIsogeny

/-! # The adjoint deck linearization on the physical norm-power line -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Variety
open scoped MonoidalCategory Classical

namespace New.Variety

/-- A prescribed integral frame and its inverse induce inverse section lifts. -/
theorem exists_sectionLiftEquiv_of_frame {R : Type} [CommRing R]
    {A : Over (Spec (.of R))} {I J : Type} (L : LineBundle A.left I) (N : LineBundle A.left J)
    (v : J × I → PointFn A.left) (frame : (N.mul L.inv).IsFrame v) :
    ∃ E : L.H0 R ≃ₗ[R] N.H0 R,
      IsPullbackVia N L (𝟙 A.left) E v ∧ IsSectionLift L N (𝟙 A.left) E.symm := by
  let vi : I × J → PointFn A.left := fun t B a ↦ Ring.inverse (v t.swap B a)
  have invFrame : (L.mul N.inv).IsFrame vi := by
    apply frame.inv.comp_of_le Prod.swap
    · rintro ⟨i,j⟩
      simp [inf_comm]
    · rintro ⟨i,j⟩ ⟨i',j'⟩ B a _ _
      simp [mul_comm]
  obtain ⟨f,hf⟩ := exists_isPullbackVia (L := L) (N := N) (𝟙 A) v frame
  obtain ⟨g,hg⟩ := exists_isPullbackVia (L := N) (N := L) (𝟙 A) vi invFrame
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_,hf,⟨vi,hg⟩⟩
  · apply LinearMap.ext
    intro s
    apply H0_ext
    intro i r₁ r₂
    refine r₁.ext_of_dominant (𝟙 _) r₂ L (fun a B t hi ha ↦ ?_)
    simp only [Category.comp_id] at hi ha ⊢
    change (f (g s)).val i B t = s.val i B t
    have h1 := hf.2 (g s) i a B t hi (by simpa using ha)
    have h2 := hg.2 s a i B t ha (by simpa using hi)
    simp only [Over.id_left,Category.comp_id] at h1 h2
    rw [h1,h2,← mul_assoc]
    change v (i,a) B t * Ring.inverse (v (i,a) B t) * _ = _
    rw [Ring.mul_inverse_cancel _ (frame.2 _ B t (by simpa using And.intro hi ha)),one_mul]
  · apply LinearMap.ext
    intro s
    apply H0_ext
    intro a r₁ r₂
    refine r₁.ext_of_dominant (𝟙 _) r₂ N (fun i B t ha hi ↦ ?_)
    simp only [Category.comp_id] at hi ha ⊢
    change (g (f s)).val a B t = s.val a B t
    have h1 := hg.2 (f s) a i B t ha (by simpa using hi)
    have h2 := hf.2 s i a B t hi (by simpa using ha)
    simp only [Over.id_left,Category.comp_id] at h1 h2
    rw [h1,h2,← mul_assoc]
    change Ring.inverse (v (i,a) B t) * v (i,a) B t * _ = _
    rw [Ring.inverse_mul_cancel _ (frame.2 _ B t (by simpa using And.intro hi ha)),one_mul]

/-- Equal Picard classes have mutually inverse integral section lifts. -/
theorem exists_sectionLiftEquiv_of_picClass {R : Type} [CommRing R]
    {A : Over (Spec (.of R))} {I J : Type} (L : LineBundle A.left I) (N : LineBundle A.left J)
    (cls : N.picClass = L.picClass) :
    ∃ E : L.H0 R ≃ₗ[R] N.H0 R,
      IsSectionLift N L (𝟙 A.left) E ∧ IsSectionLift L N (𝟙 A.left) E.symm := by
  obtain ⟨v,frame⟩ := LineBundle.picClass_eq_iff.mp cls
  obtain ⟨E,f,g⟩ := exists_sectionLiftEquiv_of_frame L N v frame
  exact ⟨E,⟨v,f⟩,g⟩

/-- A translation over the quotient at the group-algebra base fixes every
pulled section in the original integral frame. -/
theorem exists_universalLift_fixing_pullback
    {R C K I J : Type} [CommRing R] [CommRing C] [Algebra R C] [CommRing K]
    {A : Over (Spec (.of R))} {Z : Over (Spec (.of C))} {D : Over (Spec (.of K))}
    (j : Z.left ⟶ A.left) (sq : j ≫ A.hom = Z.hom ≫ specMap (algebraMap R C))
    (L : LineBundle A.left I) (N : LineBundle D.left J) (g : A.left ⟶ D.left)
    (pull : N.H0 K → L.H0 R) (hP : IsSectionLift L N g pull)
    (f : Z ⟶ Z) (overQuotient : f.left ≫ j ≫ g = j ≫ g) :
    ∃ U : Module.End C ((L.pull j).H0 C), IsSectionLift (L.pull j) (L.pull j) f.left U ∧
      ∀ s, U (pullSections (L := L) (algebraMap R C) sq rfl (pull s)) =
        pullSections (L := L) (algebraMap R C) sq rfl (pull s) := by
  obtain ⟨v,frame,values⟩ := hP
  let Q := (N.pull g).pull j
  let F := L.pull j
  let v' (a : I × J) := (v a).pull j
  have frame' : (F.mul Q.inv).IsFrame v' := frame.pull j
  obtain ⟨E,toL,fromL⟩ := exists_sectionLiftEquiv_of_frame Q F v' frame'
  have fixed : Q = Q.pull f.left := by
    have eqn : f.left ≫ (j ≫ g) = j ≫ g := overQuotient
    simp only [Q, ← LineBundle.pull_comp, eqn]
  let op : Module.End C (Q.H0 C) := pullSections (RingHom.id C) (by simp) fixed
  have geom : IsSectionLift Q Q f.left op := isSectionLift_pullSections _ _ _
  let U := E.toLinearMap.comp (op.comp E.symm.toLinearMap)
  refine ⟨U, ?_, fun s ↦ ?_⟩
  · change IsSectionLift F F f.left (E ∘ op ∘ E.symm)
    simpa only [Category.id_comp,Category.comp_id] using (show IsSectionLift F Q (𝟙 Z.left) E from ⟨_,toL⟩).comp (geom.comp fromL)
  let t : Q.H0 C := ⟨fun a ↦ (s.val a).pull (j ≫ g), s.prop.1.pull (j ≫ g),
    fun i B x hx ↦ s.prop.2 i B (x ≫ j ≫ g) hx⟩
  have inv : op t = t := by
    ext a B x
    change s.val a B ((x ≫ f.left) ≫ j ≫ g) = s.val a B (x ≫ j ≫ g)
    rw [Category.assoc, overQuotient]
  have reading : E t = pullSections (L := L) (algebraMap R C) sq rfl (pull s) := by
    refine H0_ext fun {i} h₁ h₂ ↦ h₁.ext_of_dominant (𝟙 _) h₂ Q fun a B x hi ha ↦ ?_
    simp only [Category.comp_id] at hi ha ⊢
    have hji : LandsIn (x ≫ j) (L.opens i) := landsIn_preimage.mp hi
    have hja := landsIn_preimage.mp (landsIn_preimage.mp ha)
    rw [toL.2 t i a B x hi (by simpa using ha)]
    change v (i,a) B (x ≫ j) * s.val a B ((x ≫ 𝟙 Z.left) ≫ j ≫ g) = (pull s).val i B (x ≫ j)
    rw [Category.comp_id,values s i a B (x ≫ j) hji hja,Category.assoc]
  rw [← reading]
  change E (op (E.symm (E t))) = E t
  rw [E.symm_apply_apply,inv]

open New.DiagonalizableSectionWeights in
/-- A deck action on the original line gives a single integral section on
the character algebra whenever the translations extend there over the quotient. -/
def InterpolatesDeckSections {R O : Type} [CommRing R] [CommRing O]
    {A : Over (Spec (.of R))} [AddObj A] [ModuleObj O A] {I : Type}
    (L : LineBundle A.left I) (δ : O) {T : Type} (z : T → (𝟙_ (Over (Spec (.of R))) ⟶ A))
    (U : T → Module.End R (L.H0 R)) : Prop :=
  ∀ (H : Type) [CommGroup H],
    let C := MonoidAlgebra R H
    let u := specMap (algebraMap R C)
    let Z := (Over.pullback u).obj A
    let j : Z.left ⟶ A.left := pullback.fst A.hom u
    let cart : IsPullback j Z.hom A.hom u := .of_hasPullback _ _
    ∀ (F : Z ⟶ Z), F.left ≫ j ≫ (δ • 𝟙 A).left = j ≫ (δ • 𝟙 A).left →
      ∀ v : L.H0 R, ∃ S : (L.pull j).H0 C, ∀ (χ : H →* R) (t : T),
        characterPoint j cart χ ≫ F.left ≫ j = (translation (z t)).left →
          sectionAtCharacter j cart L χ S = U t v

/-- If a line is isomorphic to a pullback, translations over the quotient act
linearly on all its sections. Their action fixes every quotient section exactly
and satisfies the group law over an arbitrary ring. -/
theorem exists_linearDeckAction_over_characters {R O : Type} [CommRing R] [CommRing O]
    {A : Over (Spec (.of R))} [AddObj A] [ModuleObj O A] {I J : Type}
    (L : LineBundle A.left I) (N : LineBundle A.left J) (δ : O)
    (cls : L.picClass = (N.pull (δ • 𝟙 A).left).picClass) :
    let T := Submodule.torsionBy O (𝟙_ (Over (Spec (.of R))) ⟶ A) δ
    ∃ (P : N.H0 R →ₗ[R] L.H0 R) (U : T → Module.End R (L.H0 R)),
      IsSectionLift L N (δ • 𝟙 A).left P ∧
      (∀ z, IsTranslationLift L z.val (U z)) ∧ U 0 = 1 ∧
      (∀ z w, U (z+w) = U z * U w) ∧ (∀ z s, U z (P s) = P s) ∧
      InterpolatesDeckSections L δ (fun z : T ↦ z.val) U := by
  intro T
  let q := δ • 𝟙 A
  let Q := N.pull q.left
  obtain ⟨E,toQ,fromQ⟩ := exists_sectionLiftEquiv_of_picClass L Q cls.symm
  let F : N.H0 R →ₗ[R] Q.H0 R := pullSections (RingHom.id R) (by simp) rfl
  have hF : IsSectionLift Q N q.left F := isSectionLift_pullSections _ _ _
  have deck (z : T) : translation z.val ≫ q = q := by
    have hz : δ • z.val = 0 := z.property
    change (𝟙 A + CartesianMonoidalCategory.toUnit A ≫ z.val) ≫ (δ • 𝟙 A) = δ • 𝟙 A
    rw [ModuleObj.comp_smul,Category.comp_id,smul_add,← ModuleObj.comp_smul,hz,AddMonObj.comp_zero,add_zero]
  have fixedLine (z : T) : Q = Q.pull (translation z.val).left := by
    rw [show Q = N.pull q.left from rfl,← LineBundle.pull_comp,← Over.comp_left,deck]
  let V (z : T) : Module.End R (Q.H0 R) := pullSections (RingHom.id R) (by simp) (fixedLine z)
  have hV (z : T) : IsTranslationLift Q z.val (V z) := isSectionLift_pullSections _ _ _
  let P := E.symm.toLinearMap.comp F
  let U (z : T) := E.symm.toLinearMap.comp ((V z).comp E.toLinearMap)
  refine ⟨P,U,?_,?_,?_,?_,?_,?_⟩
  · change IsSectionLift L N q.left (E.symm ∘ F)
    simpa only [Category.id_comp] using fromQ.comp hF
  · intro z
    change IsSectionLift L L (translation z.val).left (E.symm ∘ V z ∘ E)
    simpa only [Category.id_comp,Category.comp_id] using fromQ.comp ((hV z).comp toQ)
  · apply LinearMap.ext
    intro s
    change E.symm (V 0 (E s)) = s
    rw [← E.symm_apply_apply s]
    congr 1
    rw [E.apply_symm_apply]
    ext i B t
    change (E s).val i B (t ≫ (translation (0 : 𝟙_ _ ⟶ A)).left) = _
    simp [translation,AddMonObj.comp_zero]
  · intro z w
    apply LinearMap.ext
    intro s
    change E.symm (V (z+w) (E s)) = E.symm (V z (E (E.symm (V w (E s)))))
    rw [E.apply_symm_apply]
    congr 1
    ext i B t
    change (E s).val i B (t ≫ (translation (z.val+w.val)).left) =
      (E s).val i B ((t ≫ (translation z.val).left) ≫ (translation w.val).left)
    rw [Category.assoc,← Over.comp_left]
    simp [translation,AddMonObj.comp_add,add_assoc]
  · intro z s
    change E.symm (V z (E (E.symm (F s)))) = E.symm (F s)
    rw [E.apply_symm_apply]
    congr 1
    ext i B t
    change s.val i B ((t ≫ (translation z.val).left) ≫ q.left) = s.val i B (t ≫ q.left)
    rw [Category.assoc,← Over.comp_left,deck]

  · intro H _ C u Z j cart f hf v
    have fixed : Q.pull j = (Q.pull j).pull f.left := by
      change (N.pull q.left).pull j = ((N.pull q.left).pull j).pull f.left
      simp only [← LineBundle.pull_comp]
      rw [hf]
    obtain ⟨S, hs⟩ := New.DiagonalizableSectionWeights.exists_deckTranslate_over_characters j cart
      L Q E.symm.toLinearMap fromQ f fixed (E v)
    exact ⟨S, fun χ t eqn ↦ hs χ (translation t.val) (fixedLine t) eqn⟩

/-- If a line is isomorphic to a pullback, translations over the quotient act
linearly on all its sections. Their action fixes every quotient section exactly
and satisfies the group law over an arbitrary ring. -/
theorem exists_linearDeckAction_of_picClass {R O : Type} [CommRing R] [CommRing O]
    {A : Over (Spec (.of R))} [AddObj A] [ModuleObj O A] {I J : Type}
    (L : LineBundle A.left I) (N : LineBundle A.left J) (δ : O)
    (cls : L.picClass = (N.pull (δ • 𝟙 A).left).picClass) :
    let T := Submodule.torsionBy O (𝟙_ (Over (Spec (.of R))) ⟶ A) δ
    ∃ (P : N.H0 R →ₗ[R] L.H0 R) (U : T → Module.End R (L.H0 R)),
      IsSectionLift L N (δ • 𝟙 A).left P ∧
      (∀ z, IsTranslationLift L z.val (U z)) ∧ U 0 = 1 ∧
      (∀ z w, U (z+w) = U z * U w) ∧ ∀ z s, U z (P s) = P s := by
  obtain ⟨P,U,lift,acts,one,mul,fixed,_⟩ := exists_linearDeckAction_over_characters L N δ cls
  exact ⟨P,U,lift,acts,one,mul,fixed⟩

end New.Variety


namespace ERH.VacuumDescent.CubicalFibreModel

/-- Over any test algebra at a physical place, the adjoint CM isogeny
linearizes the actual norm-power line. Every adjoint-kernel element acts on
this same line and fixes the pull of its principal sections exactly. -/
theorem physicalIntegralModelAbove_adjointDeckAction
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)
    (coeff : IntermediateField ℚ ℂ) [NumberField coeff]
    (b : 𝓞 (P.E s)) {n : ℕ} (norm : b * star b = (n : 𝓞 (P.E s)))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (C : Type) [CommRing C] [Algebra (embValRing (p := p)) C] :
    let N := (physicalIntegralModelAbove P s coeff).val
    let G := N.stage.toMarkedPrincipalCMStage
    let σ := N.F.val.toRingHom
    let D := G.principal
    let M := D.model G.parallelogram
    let R := embValRing (p := p)
    let A := placeModel σ M p
    let π : A.left ⟶ D.group.left := pullback.fst M.group.hom (integralBase σ p)
    let u := specMap (algebraMap R C)
    let Z := (Over.pullback u).obj A
    let j : Z.left ⟶ A.left := pullback.fst A.hom u
    let L := (placeLine σ M p n).pull j
    let K := (D.line.pull π).pull j
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
    letI : ModuleObj (𝓞 (P.E s)) Z := instModuleObjObjOverSchemePullback (A := A) u
    let T := Submodule.torsionBy (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of C))) ⟶ Z) (star b)
    ∃ (pull : K.H0 C →ₗ[C] L.H0 C) (U : T → Module.End C (L.H0 C)),
      IsSectionLift L K (star b • 𝟙 Z).left pull ∧ (∀ z, IsTranslationLift L z.val (U z)) ∧
      U 0 = 1 ∧ (∀ z w, U (z+w) = U z * U w) ∧ ∀ z f, U z (pull f) = pull f := by
  intro N G σ D M R A π u Z j L K
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
  let : ModuleObj (𝓞 (P.E s)) Z := instModuleObjObjOverSchemePullback (A := A) u
  have cls := G.pull_cm_eq_nsmul P s (star b) (show star b * star (star b) = (n : 𝓞 (P.E s)) by
    rw [star_star,mul_comm,norm])
  have sq : (star b • 𝟙 Z).left ≫ (j ≫ π) = (j ≫ π) ≫ (star b • 𝟙 D.group).left := by
    have h := (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) u).smul_id_comp (star b)
    have h' := (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := D.group) (integralBase σ p)).smul_id_comp (star b)
    rw [← Category.assoc,show (star b • 𝟙 Z).left ≫ j = _ from h,Category.assoc,
      show (star b • 𝟙 A).left ≫ π = _ from h']
    exact (Category.assoc j π _).symm
  apply exists_linearDeckAction_of_picClass L K (star b)
  change ((D.line.pow n).pull (j ≫ π)).picClass = (D.line.pull ((star b • 𝟙 Z).left ≫ j ≫ π)).picClass
  have pulled := congrArg (Pic.pull (j ≫ π)) ((LineBundle.picClass_pow (L := D.line) n).trans cls.symm)
  exact pulled.trans (congrArg (fun f : Z.left ⟶ D.group.left ↦ (D.line.pull f).picClass) sq.symm)

end ERH.VacuumDescent.CubicalFibreModel

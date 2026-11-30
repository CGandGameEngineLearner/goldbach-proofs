import New.Derivatives.Vacuum.WildPrincipalUnitInterpolation

/-! # Finite coordinate tests for the universal point in the marked adjoint kernel -/

noncomputable section

namespace New.GeneralLevelSurj

open AlgebraicGeometry CategoryTheory NumberField
open scoped MonoidalCategory

variable {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {E : Type} [Field E] [CMType E] [WeilData E] {𝔪 : Modulus E}
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B] [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B}

/-- One can decide whether a family of actual algebraic points extends to
the diagonalizable character scheme by checking the inverse Fourier sums on
any algebra-generating set of coordinates. A successful extension is unique. -/
theorem CRTWeilLevelBundle.kernelCoordinates_iff (T : CRTWeilLevelBundle (p := p) 𝔪 e)
    {B : Type} [CommRing B] [Algebra (embValRing (p := p)) B]
    (gens : Set B) (generates : Algebra.adjoin (embValRing (p := p)) gens = ⊤)
    (x : Multiplicative R_B → B →ₐ[embValRing (p := p)] embValRing (p := p)) :
    let H := Multiplicative R_B
    let R := embValRing (p := p)
    let C := MonoidAlgebra R (H →* ℂˣ)
    (∃! q : B →ₐ[R] C, ∀ (h : H) (b : B),
      MonoidAlgebra.lift R R _ (integralEvaluation h) (q b) = x h b) ↔
    ∀ b ∈ gens, ∀ z : H,
      (Fintype.card H : ℂ)⁻¹ * ∑ h : H, (((T.η z h)⁻¹ : ℂˣ) : ℂ) * (x h b : ℂ) ∈ R := by
  intro H R C
  constructor
  · rintro ⟨q,hq,_⟩ b _ z
    exact ((T.exists_interpolant_iff fun h ↦ x h b).mp ⟨q b,fun h ↦ hq h b⟩) z
  · intro hint
    let ev : C →ₐ[R] (H → R) := AlgHom.pi (fun h ↦ MonoidAlgebra.lift R R _ (integralEvaluation h))
    let read := AlgHom.pi x
    have gen : Algebra.adjoin R gens ≤ ev.range.comap read := by
      apply Algebra.adjoin_le_iff.mpr
      intro b hb
      obtain ⟨c,hc⟩ := (T.exists_interpolant_iff fun h ↦ x h b).mpr (hint b hb)
      exact ⟨c,funext hc⟩
    have lift b : read b ∈ ev.range := gen (generates.symm ▸ Algebra.mem_top)
    let equiv := AlgEquiv.ofInjective ev T.evaluation_injective
    let q := equiv.symm.toAlgHom.comp (read.codRestrict ev.range lift)
    have spec (h : H) (b : B) : MonoidAlgebra.lift R R _ (integralEvaluation h) (q b) = x h b :=
      congrFun (congrArg Subtype.val (equiv.apply_symm_apply ⟨read b,lift b⟩)) h
    refine ⟨q,spec,fun g hg ↦ ?_⟩
    apply AlgHom.ext
    intro b
    exact T.evaluation_injective (funext fun h ↦ (hg h b).trans (spec h b).symm)

end New.GeneralLevelSurj

namespace ERH.VacuumDescent.CubicalFibreModel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Variety New.GeneralLevelSurj
open scoped MonoidalCategory

/-- On the actual integral CM model, choose finitely many coordinates of the
scheme-theoretic adjoint kernel. Every family of its individual points has
canonical coordinate readings. Their inverse Fourier coefficients on these
generators are integral if and only if a single adjoint-killed point
interpolates them all on the receiver's diagonalizable base. -/
theorem MarkedPrincipalCMStage.adjointKernel_finiteCoordinateTest
    {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    {P : Parameters k} {s : ℕ} {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (β : 𝓞 (P.E s)) (hβ : β ≠ 0)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p] {𝔪 : Modulus (P.E s)}
    {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B] [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    {e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B} (T : CRTWeilLevelBundle (p := p) 𝔪 e) :
    let H := Multiplicative R_B
    let R := embValRing (p := p)
    let C := MonoidAlgebra R (H →* ℂˣ)
    let σ := F.val.toRingHom
    let D := G.principal
    let A := placeModel σ (D.model G.parallelogram) p
    let u := specMap (algebraMap R C)
    let Z := (Over.pullback u).obj A
    let j : Z.left ⟶ A.left := pullback.fst A.hom u
    letI : ModuleObj (𝓞 (P.E s)) D.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
    letI : ModuleObj (𝓞 (P.E s)) Z := instModuleObjObjOverSchemePullback (A := A) u
    let m : A ⟶ A := star β • 𝟙 A
    ∃ (B : CommAlgCat R) (ι : specOver R B ⟶ A), IsFiniteKernelRing m B ι ∧
      ∃ gens : Finset B, Algebra.adjoin R (gens : Set B) = ⊤ ∧
      ∀ y : H → (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A), (∀ h, star β • y h = 0) →
      ∃ f : H → B →ₐ[R] R, (∀ h, (specOver.map (f h) ≫ ι).left = (y h).left) ∧
        ((∀ b ∈ gens, ∀ z : H, (Fintype.card H : ℂ)⁻¹ *
          ∑ h : H, (((T.η z h)⁻¹ : ℂˣ) : ℂ) * (f h b : ℂ) ∈ R) ↔
        ∃ t : 𝟙_ (Over (Spec (CommRingCat.of C))) ⟶ Z, star β • t = 0 ∧
          ∀ h : H, specMap (MonoidAlgebra.lift R R _ (integralEvaluation h)).toRingHom ≫ t.left ≫ j =
            (y h).left) := by
  intro H R C σ D A u Z j
  let : ModuleObj (𝓞 (P.E s)) D.group := G.action
  let : ModuleObj (𝓞 (P.E s)) A := instModuleObjObjOverSchemePullback (A := D.group) (integralBase σ p)
  let : ModuleObj (𝓞 (P.E s)) Z := instModuleObjObjOverSchemePullback (A := A) u
  intro m
  have : IsIsogeny m := isIsogeny_globalOrderScalar A (star β) (by simpa using hβ)
  obtain ⟨B,ι,ker⟩ := exists_finite_kernel_ring (f := m) (inferInstance : IsFinite m.left)
  let : Module.Finite R B := ker.finite
  obtain ⟨gens,gen⟩ := Algebra.FiniteType.out (R := R) (A := B)
  refine ⟨B,ι,ker,gens,gen,fun y hy ↦ ?_⟩
  let i : specOver R R ⟶ 𝟙_ (Over (Spec (CommRingCat.of R))) := CartesianMonoidalCategory.toUnit _
  have base : i.left = 𝟙 _ := by simp [i,specOver]
  have reads (h : H) : ∃ f : B →ₐ[R] R, (specOver.map f ≫ ι).left = (y h).left := by
    have hz : (i ≫ y h) ≫ m = 0 := by simp only [Category.assoc,m,ModuleObj.comp_smul,Category.comp_id,hy,AddMonObj.comp_zero]
    obtain ⟨z,comm⟩ := ker.exists_comp_eq _ hz
    obtain ⟨f,rfl⟩ := specOver.map_bijective.surjective z
    refine ⟨f,?_⟩
    have obs := congrArg (fun g : specOver R R ⟶ A ↦ g.left) comm
    simpa only [Over.comp_left,base,Category.id_comp] using obs
  choose f reading using reads
  refine ⟨f,reading,?_⟩
  let bc := isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) u
  constructor
  · intro integral
    obtain ⟨q,hq,_⟩ := (T.kernelCoordinates_iff (gens : Set B) gen f).mpr integral
    let k₀ : (Over.map u).obj (𝟙_ (Over (Spec (CommRingCat.of C)))) ⟶ specOver R C :=
      Over.homMk (𝟙 _) (by simp [specOver,u])
    let a := k₀ ≫ specOver.map q ≫ ι
    let t := bc.pointEquiv.symm a
    have dead : a ≫ m = 0 := by simp only [a,Category.assoc,ker.comp_eq_zero,AddMonObj.comp_zero]
    have scalar : star β • a = 0 := by simpa only [m,ModuleObj.comp_smul,Category.comp_id] using dead
    have ht : star β • t = 0 := by
      apply bc.pointEquiv.injective
      rw [map_smul, map_zero, show bc.pointEquiv t = a from bc.pointEquiv.apply_symm_apply a,scalar]
    have htj : t.left ≫ j = (specOver.map q ≫ ι).left := by
      have eq := congrArg (fun g : (Over.map u).obj (𝟙_ (Over (Spec (CommRingCat.of C)))) ⟶ A ↦ g.left)
        (bc.pointEquiv.apply_symm_apply a)
      change t.left ≫ j = 𝟙 _ ≫ (specOver.map q ≫ ι).left at eq
      simpa only [Category.id_comp] using eq
    refine ⟨t,ht,fun h ↦ ?_⟩
    let ev := MonoidAlgebra.lift R R (H →* ℂˣ) (integralEvaluation h)
    have eq : ev.comp q = f h := AlgHom.ext (hq h)
    rw [htj, ← reading h]
    change (specOver.map ev).left ≫ (specOver.map q ≫ ι).left = _
    have comp : specOver.map ev ≫ specOver.map q ≫ ι = specOver.map (f h) ≫ ι := by
      rw [specOver.map_comp_assoc,eq]
    exact congrArg (fun g : specOver R R ⟶ A ↦ g.left) comp
  · rintro ⟨t,ht,interp⟩ b _ z
    let back : specOver R C ⟶ (Over.map u).obj (𝟙_ (Over (Spec (CommRingCat.of C)))) :=
      Over.homMk (𝟙 _) (by simp [specOver,u])
    let a := back ≫ bc.pointEquiv t
    have killed : a ≫ m = 0 := by
      change (back ≫ bc.pointEquiv t) ≫ (star β • 𝟙 A) = 0
      rw [ModuleObj.comp_smul,Category.comp_id, ← ModuleObj.comp_smul, ← map_smul,ht,map_zero,AddMonObj.comp_zero]
    obtain ⟨w,hw⟩ := ker.exists_comp_eq a killed
    obtain ⟨q,rfl⟩ := specOver.map_bijective.surjective w
    have core : (specOver.map q ≫ ι).left = t.left ≫ j := by
      have obs := congrArg (fun g : specOver R C ⟶ A ↦ g.left) hw
      change _ = 𝟙 _ ≫ t.left ≫ j at obs
      simpa only [Category.id_comp] using obs
    let : IsClosedImmersion ι.left := ker.isClosedImmersion
    let : Mono ι := Over.mono_of_mono_left _
    have ringEq (h : H) : (MonoidAlgebra.lift R R _ (integralEvaluation h)).comp q = f h := by
      let ev := MonoidAlgebra.lift R R (H →* ℂˣ) (integralEvaluation h)
      apply specOver.map_bijective.injective
      apply (cancel_mono ι).mp
      apply Over.OverMorphism.ext
      calc (specOver.map (ev.comp q) ≫ ι).left = (specOver.map ev ≫ specOver.map q ≫ ι).left :=
             congrArg (fun g : specOver R R ⟶ A ↦ g.left) (specOver.map_comp_assoc q ev ι).symm
           _ = specMap ev.toRingHom ≫ t.left ≫ j := congrArg ((specOver.map ev).left ≫ ·) core
           _ = (specOver.map (f h) ≫ ι).left := (interp h).trans (reading h).symm
    exact ((T.exists_interpolant_iff fun h ↦ f h b).mp ⟨q b, fun h ↦ AlgHom.congr_fun (ringEq h) b⟩) z


end ERH.VacuumDescent.CubicalFibreModel

namespace New.GeneralLevelSurj

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New.Variety New.DiagonalizableSectionWeights
open scoped MonoidalCategory

/-- For any additive marking of the physical adjoint-kernel displacements,
only the pure wild CRT row needs interpolation. Pulling the fixed row offset
to the universal base and adding the single wild interpolation gives every
mixed row with exactly its specified character specializations. -/
theorem rows_of_wildTarget
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {E : Type} [Field E] [CMType E] [WeilData E]
    {𝔪 : Modulus E} {R_P R_C R_B : Type} [CommRing R_P] [CommRing R_C] [CommRing R_B]
    [Fintype R_P] [Fintype R_C] [Fintype R_B] [DecidableEq R_P] [DecidableEq R_C] [DecidableEq R_B]
    (e : 𝔪.ResidueRing ≃+* (R_P × R_C) × R_B)
    {O : Type} [CommRing O] (δ : O) (A : Over (Spec (CommRingCat.of (embValRing (p := p)))))
    [IsAbelianScheme A] [ModuleObj O A] :
    let H := Multiplicative R_B
    let R := embValRing (p := p)
    let C := MonoidAlgebra R (H →* ℂˣ)
    let u := specMap (algebraMap R C)
    let Z := (Over.pullback u).obj A
    let j : Z.left ⟶ A.left := pullback.fst A.hom u
    letI : ModuleObj O Z := instModuleObjObjOverSchemePullback (A := A) u
    ∀ (target : 𝔪.ResidueRing →+ (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A)), (∀ r, δ • target r = 0) →
    ∀ t : 𝟙_ (Over (Spec (CommRingCat.of C))) ⟶ Z, δ • t = 0 →
      (∀ h : H, specMap (MonoidAlgebra.lift R R _ (integralEvaluation h)).toRingHom ≫ t.left ≫ j =
        (target (e.symm ((0,0),Multiplicative.toAdd h))).left) →
      ∀ x : Multiplicative R_P × Multiplicative R_C,
      ∃ row : 𝟙_ (Over (Spec (CommRingCat.of C))) ⟶ Z, δ • row = 0 ∧
        ∀ h : H, specMap (MonoidAlgebra.lift R R _ (integralEvaluation h)).toRingHom ≫ row.left ≫ j =
          (target (e.symm ((Multiplicative.toAdd x.1,Multiplicative.toAdd x.2),Multiplicative.toAdd h))).left := by
  intro H R C u Z j
  let : ModuleObj O Z := instModuleObjObjOverSchemePullback (A := A) u
  intro target kill t ht hread x
  let base := e.symm ((Multiplicative.toAdd x.1,Multiplicative.toAdd x.2),0)
  let bc := isGroupBaseChange_counit (O := O) (A := A) u
  let row := bc.pullSection (target base) + t
  have dead : δ • row = 0 := by simp only [row,smul_add, ← map_smul,kill,map_zero,ht,add_zero]
  refine ⟨row,dead,fun h ↦ ?_⟩
  let χ := integralEvaluation (p := p) h
  let evh := MonoidAlgebra.lift R R (H →* ℂˣ) χ
  have split : specMap evh.toRingHom ≫ u = 𝟙 _ := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact evh.comp_algebraMap
  obtain ⟨ev,read,_⟩ := characterTranslateLift (O := O) A (LineBundle.one : LineBundle A.left Unit) χ
  have baseRead : ev (bc.pullSection (target base)) = target base := by
    apply Over.OverMorphism.ext
    have carr : (bc.pullSection (target base)).left ≫ j = u ≫ (target base).left := bc.pullSection_comp _
    rw [read,carr, ← Category.assoc,split,Category.id_comp]
  have wildRead : ev t = target (e.symm ((0,0),Multiplicative.toAdd h)) :=
    Over.OverMorphism.ext ((read t).trans (hread h))
  have add : base + e.symm ((0,0),Multiplicative.toAdd h) =
      e.symm ((Multiplicative.toAdd x.1,Multiplicative.toAdd x.2),Multiplicative.toAdd h) := by
    simp [base, ← map_add]
  have obs : ev row = target (e.symm ((Multiplicative.toAdd x.1,Multiplicative.toAdd x.2),Multiplicative.toAdd h)) := by
    rw [show row = bc.pullSection (target base) + t from rfl,map_add,baseRead,wildRead,← map_add,add]
  exact (read row).symm.trans (congrArg (fun z : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ A ↦ z.left) obs)

end New.GeneralLevelSurj

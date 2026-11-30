import Lib.General.Geometry.MorphismCoefficients
import Lib.GroupScheme.Raynaud.IdealKernelBaseChange
import Lib.Shimura.AbelianScheme.GlobalCMScalarIsogeny
import New.Derivatives.Vacuum.CMIdealQuotient
import New.Derivatives.Vacuum.MarkedCMTorsion
import New.Derivatives.Vacuum.PrincipalThetaGraphDescent

/-! # The ideal-level kernel on the marked integral CM stage -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField New New.Variety New.Space New.Raynaud
open scoped TensorProduct

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
  {F : IntermediateField ℚ ℂ} [NumberField F] (G : MarkedPrincipalCMStage P s F)

/-- A single extension realizes every complex evaluation of a finite kernel
algebra over the global integers. The factoring integral evaluation is unique. -/
theorem exists_integralKernelEvaluationField {M : IntermediateField ℚ ℂ} [NumberField M]
    (B : CommAlgCat (𝓞 M)) [Module.Finite (𝓞 M) B] :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T), M ≤ T ∧ ∀ f : B →+* ℂ,
      ∃! g : B →+* 𝓞 T, (T.val.toRingHom.comp (algebraMap (𝓞 T) T)).comp g = f := by
  classical
  let : Module.Finite ℤ B := Module.Finite.trans (𝓞 M) B
  let D := ℚ ⊗[ℤ] B
  let extend (f : B →+* ℂ) : D →ₐ[ℚ] ℂ :=
    Algebra.TensorProduct.lift (Algebra.ofId ℚ ℂ) f.toIntAlgHom fun _ _ ↦ Commute.all _ _
  have eval (f : B →+* ℂ) (b : B) : extend f (1 ⊗ₜ[ℤ] b) = f b := by
    exact (Algebra.TensorProduct.lift_tmul (Algebra.ofId ℚ ℂ) f.toIntAlgHom
      (fun _ _ ↦ Commute.all _ _) (1 : ℚ) b).trans (by rw [map_one, one_mul]; rfl)
  let : Finite (B →+* ℂ) := Finite.of_injective extend fun f g eqn ↦
    RingHom.ext fun b ↦ (eval f b).symm.trans ((congrArg (fun u : D →ₐ[ℚ] ℂ ↦ u (1 ⊗ₜ[ℤ] b)) eqn).trans (eval g b))
  let := Fintype.ofFinite (B →+* ℂ)
  obtain ⟨gen, hgen⟩ := Algebra.FiniteType.out (R := ℤ) (A := B)
  let values := (Finset.univ : Finset (B →+* ℂ)).biUnion fun f ↦ gen.image f
  let T := M ⊔ IntermediateField.adjoin ℚ (values : Set ℂ)
  have integral (f : B →+* ℂ) (b : B) : IsIntegral ℤ (f b) :=
    (IsIntegral.of_finite ℤ b).map f.toIntAlgHom
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (values : Set ℂ)) := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z hz
    obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hf
    exact (integral f b).tower_top
  have : FiniteDimensional ℚ T := IntermediateField.finiteDimensional_sup _ _
  have nf : NumberField T := {}
  refine ⟨T, nf, le_sup_left, fun f ↦ ?_⟩
  have inT (b : B) : f b ∈ T := by
    have hb : b ∈ Algebra.adjoin ℤ (gen : Set B) := hgen ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      exact (le_sup_right : IntermediateField.adjoin ℚ (values : Set ℂ) ≤ T)
        (IntermediateField.subset_adjoin ℚ _ (Finset.mem_biUnion.mpr
          ⟨f, Finset.mem_univ _, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩))
    | algebraMap z => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let s := f.codRestrict T.toSubring inT
  let g : B →+* 𝓞 T := s.codRestrict (integralClosure ℤ T).toSubring fun b ↦
    (IsIntegral.of_finite ℤ b).map s.toIntAlgHom
  refine ⟨g, rfl, fun h eqn ↦ RingHom.ext fun b ↦ ?_⟩
  exact RingOfIntegers.ext (Subtype.ext (RingHom.congr_fun eqn b))

/-- Every geometric point killed by the specified isogeny comes from a unique
point of its finite kernel algebra over the integers of the given overfield. -/
def IntegralKernelPointsOver {M T : IntermediateField ℚ ℂ} (hMT : M ≤ T)
    {X Y : Over (Spec (.of (𝓞 M)))} [AddObj Y] (q : X ⟶ Y)
    (B : CommAlgCat (𝓞 M)) (j : specOver (𝓞 M) B ⟶ X) : Prop :=
  ∀ x : Over.mk (complexBase M.val.toRingHom) ⟶ X, x ≫ q = 0 →
    ∃! g : B →+* 𝓞 T, g.comp (algebraMap (𝓞 M) B) = ringOfIntegersIncl hMT ∧
      complexBase T.val.toRingHom ≫ specMap g ≫ j.left = x.left

/-- The same kernel and the same inclusion give integral sections over a
single finite extension and over every larger number field. -/
theorem exists_integralKernelPointField {M : IntermediateField ℚ ℂ} [NumberField M]
    {X Y : Over (Spec (.of (𝓞 M)))} [AddObj Y] {q : X ⟶ Y}
    {B : CommAlgCat (𝓞 M)} {j : specOver (𝓞 M) B ⟶ X} (ker : IsFiniteKernelRing q B j) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (hMT : M ≤ T),
      ∀ (U : IntermediateField ℚ ℂ) (hTU : T ≤ U),
        IntegralKernelPointsOver (hMT.trans hTU) q B j := by
  let : Module.Finite (𝓞 M) B := ker.finite
  let : IsClosedImmersion j.left := ker.isClosedImmersion
  obtain ⟨T, nf, hMT, factors⟩ := exists_integralKernelEvaluationField B
  refine ⟨T, nf, hMT, fun U hTU x hx ↦ ?_⟩
  obtain ⟨z, hz⟩ := ker.exists_comp_eq x hx
  obtain ⟨f, hf⟩ := Spec.map_surjective z.left
  obtain ⟨t, ht, _⟩ := factors f.hom
  let g := (ringOfIntegersIncl hTU).comp t
  let emb := U.val.toRingHom.comp (algebraMap (𝓞 U) U)
  have fac : emb.comp g = f.hom := ht
  have red : complexBase U.val.toRingHom ≫ specMap g = z.left :=
    (ModelDescent.spMap_comp_eq fac).trans hf
  have base : f.hom.comp (algebraMap (𝓞 M) B) = M.val.toRingHom.comp (algebraMap (𝓞 M) M) := by
    apply_fun (fun h ↦ specMap h) using fun _ _ he ↦ congrArg CommRingCat.Hom.hom (Spec.map_injective he)
    change specMap (f.hom.comp (algebraMap (𝓞 M) B)) = _
    rw [← ModelDescent.spMap_comp_eq (f := algebraMap (𝓞 M) B) (g := f.hom) rfl, show specMap f.hom = _ from hf]
    exact z.w
  refine ⟨g, ⟨RingHom.ext (fun a ↦ RingOfIntegers.ext (Subtype.ext ?_)), ?_⟩, ?_⟩
  · exact (RingHom.congr_fun fac _).trans (RingHom.congr_fun base a)
  · rw [← Category.assoc, red]
    exact congrArg CommaMorphism.left hz
  · intro h hh
    have eqn : complexBase U.val.toRingHom ≫ specMap h = complexBase U.val.toRingHom ≫ specMap g := by
      apply (cancel_mono j.left).mp
      rw [Category.assoc, hh.2, red]
      exact (congrArg CommaMorphism.left hz).symm
    have eqh : emb.comp h = emb.comp g := by
      have same : specMap (emb.comp h) = specMap (emb.comp g) :=
        (ModelDescent.spMap_comp_eq (f := h) (g := emb) rfl).symm.trans
          (eqn.trans (ModelDescent.spMap_comp_eq (f := g) (g := emb) rfl))
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective same)
    exact RingHom.ext fun b ↦ RingOfIntegers.ext (Subtype.ext (RingHom.congr_fun eqh b))

/-- The complex points of the integral group killed by an ideal have its absolute norm
as their cardinality, with the action fixed by the exponential marking. -/
theorem MarkedPrincipalCMStage.card_idealTorsion (I : Ideal (𝓞 (P.E s))) (hI : I ≠ ⊥) :
    letI := G.action
    Nat.card (Submodule.torsionBySet (𝓞 (P.E s)) (Over.mk (complexBase F.val.toRingHom) ⟶ G.principal.group) I) =
      I.absNorm := by
  let := G.action
  let M := G.principal.model G.parallelogram
  let : ModuleObj (𝓞 (P.E s)) M.group := G.action
  let f := markedTorsionLinear (M := M) G.uniformisation G.lattice G.cm_marked
  have injective : Function.Injective f := markedTorsionPoint_injective (M := M) G.uniformisation G.lattice
  let U := Submodule.torsionBySet (𝓞 (P.E s)) (AdelicTorsion (P.E s) Unit) I
  let V := Submodule.torsionBySet (𝓞 (P.E s)) (Over.mk (complexBase F.val.toRingHom) ⟶ M.group) I
  have mem (x : AdelicTorsion (P.E s) Unit) : f x ∈ V ↔ x ∈ U := by
    simp only [U, V, Submodule.mem_torsionBySet_iff]
    constructor
    · intro h a
      apply injective
      rw [f.map_smul, f.map_zero, h a]
    · intro h a
      rw [← f.map_smul, h a, f.map_zero]
  let send (x : U) : V := ⟨f x, (mem x).mpr x.property⟩
  have onto : Function.Surjective send := by
    rintro ⟨y, hy⟩
    have hy' := (Submodule.mem_torsionBySet_iff _ _).mp hy ⟨(I.absNorm : 𝓞 (P.E s)), I.absNorm_mem⟩
    have hyN : I.absNorm • y = 0 := by simpa only [Nat.cast_smul_eq_nsmul] using hy'
    have inRange : y ∈ f.range :=
      (mem_range_markedTorsionLinear_iff (M := M) G.uniformisation G.lattice G.cm_marked y).mpr
        ⟨I.absNorm, by simpa using hI, hyN⟩
    obtain ⟨x, rfl⟩ := inRange
    exact ⟨⟨x, (mem x).mp hy⟩, rfl⟩
  let e : U ≃ V := Equiv.ofBijective send ⟨fun _ _ h ↦ Subtype.ext (injective (congrArg Subtype.val h)), onto⟩
  exact (Nat.card_congr e.symm).trans (by simpa [U] using (New.card_torsionBySet_adelicTorsion (n := Unit) hI))

/-- Every nonzero ideal level on the specified integral group is represented by a finite flat
closed subgroup of constant rank equal to its norm. The quotient order acts on this same
subgroup by the ambient endomorphisms. -/
theorem MarkedPrincipalCMStage.exists_flatIdealKernel (I : Ideal (𝓞 (P.E s))) (hI : I ≠ ⊥) :
    letI := G.action
    ∃ (B : CommAlgCat (𝓞 F)) (j : specOver (𝓞 F) B ⟶ G.principal.group)
      (_ : AddObj (specOver (𝓞 F) B)) (_ : ModuleObj (𝓞 (P.E s) ⧸ I) (specOver (𝓞 F) B)),
      Module.Finite (𝓞 F) B ∧ Module.Flat (𝓞 F) B ∧ IsClosedImmersion j.left ∧ IsAdditive j ∧
      RepresentsIdealKernel I j ∧ (∀ v : PrimeSpectrum (𝓞 F), Module.rankAtStalk (R := 𝓞 F) B v = I.absNorm) ∧
      ∀ (T : Over (Spec (.of (𝓞 F)))) (a : 𝓞 (P.E s)) (y : T ⟶ specOver (𝓞 F) B),
        (Ideal.Quotient.mk I a • y) ≫ j = a • (y ≫ j) := by
  let := G.action
  obtain ⟨B, j, fin, flat, closed, rep⟩ := exists_idealKernel I hI (isIsogeny_globalOrderScalar G.principal.group)
  have := Over.mono_of_mono_left j
  let := idealKernelAddObj I rep
  obtain ⟨mod, add, act⟩ := idealKernel_residueAction I rep
  let := (F.val.toRingHom.comp (algebraMap (𝓞 F) F)).toAlgebra
  exact ⟨B, j, inferInstance, mod, fin, flat, closed, add, rep,
    fun v ↦ (rep.rankAtStalk_eq_card ℂ v).trans (G.card_idealTorsion I hI), act⟩

/-- The ideal-level group on the normalized physical stage and its completions.
The same finite flat algebra gives the completed group at every place, with
its rank and its Cartesian map to the prescribed global inclusion. -/
theorem MarkedPrincipalCMStage.completedIdealKernels (I : Ideal (𝓞 (P.E s))) (hI : I ≠ ⊥) :
    let R := 𝓞 F
    let A := G.principal.group
    letI := G.action
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A)
      (_ : AddObj (specOver R B)) (_ : ModuleObj (𝓞 (P.E s) ⧸ I) (specOver R B)),
      Module.Finite R B ∧ Module.Flat R B ∧ IsClosedImmersion j.left ∧
      IsAdditive j ∧ RepresentsIdealKernel I j ∧
      (∀ (T : Over (Spec (.of R))) (a : 𝓞 (P.E s)) (y : T ⟶ specOver R B),
        (Ideal.Quotient.mk I a • y) ≫ j = a • (y ≫ j)) ∧
      (∀ v : PrimeSpectrum R, Module.rankAtStalk (R := R) B v = I.absNorm) ∧
      ∀ w : FinPlace F,
        let V := w.adicCompletionIntegers F
        let b := specMap (algebraMap R V)
        let Z := (Over.pullback b).obj A
        let C := V ⊗[R] B
        ∃ i : specOver V C ⟶ Z, IsClosedImmersion i.left ∧
          RepresentsIdealKernel (C := .of V C) I i ∧ Module.Finite V C ∧ Module.Free V C ∧
          Module.finrank V C = I.absNorm ∧ IsPullback i.left
            (specMap (Algebra.TensorProduct.includeRight : B →ₐ[R] C).toRingHom) (pullback.fst A.hom b) j.left := by
  let R := 𝓞 F
  let A := G.principal.group
  let := G.action
  obtain ⟨B, j, ab, mod, fin, flat, closed, add, rep, rank, action⟩ :=
    G.exists_flatIdealKernel I hI
  refine ⟨B, j, ab, mod, fin, flat, closed, add, rep, action, rank, fun w ↦ ?_⟩
  let V := w.adicCompletionIntegers F
  let b := specMap (algebraMap R V)
  let C := V ⊗[R] B
  obtain ⟨i, hi, pb⟩ := rep.baseChange (isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := A) b)
  have : Module.Free V C := Module.free_of_flat_of_isLocalRing
  have deg := (Module.rankAtStalk_baseChange (M := B) (⊥ : PrimeSpectrum V)).trans (rank _)
  rw [Module.rankAtStalk_eq_finrank_of_free] at deg
  exact ⟨i, MorphismProperty.of_isPullback pb.flip closed, hi, inferInstance, inferInstance, deg, pb⟩

/-- The given forward and reverse maps realize the ideal quotient over the integers,
including its universal properties and its finite flat kernel at each completion. -/
def MarkedPrincipalCMStage.IsIntegralIdealQuotient (G : MarkedPrincipalCMStage P s F)
    (I : Ideal (𝓞 (P.E s))) {Y : Over (Spec (.of (𝓞 F)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    (q : G.principal.group ⟶ Y) (r : Y ⟶ G.principal.group) : Prop :=
    let R := 𝓞 F
    let A := G.principal.group
    letI := G.action
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A),
      IsLinear (R := 𝓞 (P.E s)) q ∧ IsLinear (R := 𝓞 (P.E s)) r ∧ IsIsogeny q ∧ IsIsogeny r ∧
      q ≫ r = I.absNorm • 𝟙 A ∧ r ≫ q = I.absNorm • 𝟙 Y ∧ Module.Finite R B ∧ Module.Flat R B ∧
      IsClosedImmersion j.left ∧ RepresentsIdealKernel I j ∧
      (∀ {T : Over (Spec (.of R))} (x : T ⟶ A), x ≫ q = 0 ↔ ∃ y, y ≫ j = x) ∧
      (∀ (Z : Over (Spec (.of R))) [AddObj Z] [ModuleObj (𝓞 (P.E s)) Z]
        (f : A ⟶ Z) [IsLinear (R := 𝓞 (P.E s)) f], j ≫ f = 0 →
          ∃! t : Y ⟶ Z, IsLinear (R := 𝓞 (P.E s)) t ∧ q ≫ t = f) ∧
      ∀ w : FinPlace F,
        let V := w.adicCompletionIntegers F
        let C := V ⊗[R] B
        let b := specMap (algebraMap R V)
        let q' := (Over.pullback b).map q
        ∃ i : specOver V C ⟶ (Over.pullback b).obj A, IsClosedImmersion i.left ∧ IsLinear (R := 𝓞 (P.E s)) q' ∧ IsIsogeny q' ∧
          RepresentsIdealKernel (C := .of V C) I i ∧ Module.Free V C ∧ Module.finrank V C = I.absNorm ∧
          (∀ {T : Over (Spec (.of V))} (x : T ⟶ (Over.pullback b).obj A), x ≫ q' = 0 ↔ ∃ y, y ≫ i = x) ∧
          (∀ (Z : Over (Spec (.of V))) [AddObj Z] [ModuleObj (𝓞 (P.E s)) Z]
            (f : (Over.pullback b).obj A ⟶ Z) [IsLinear (R := 𝓞 (P.E s)) f], i ≫ f = 0 →
              ∃! t : (Over.pullback b).obj Y ⟶ Z, IsLinear (R := 𝓞 (P.E s)) t ∧ q' ≫ t = f) ∧
          IsPullback i.left (specMap (Algebra.TensorProduct.includeRight : B →ₐ[R] C).toRingHom)
            (pullback.fst A.hom b) j.left

/-- Restriction from the integral overfield identifies all the ideal torsion
with the marked complex torsion. In particular the integral points have the ideal norm as their cardinality. -/
def MarkedPrincipalCMStage.HasFullIntegralIdealTorsion {T : IntermediateField ℚ ℂ}
    (hFT : F ≤ T) (I : Ideal (𝓞 (P.E s))) : Prop :=
  letI := G.action
  let U := Submodule.torsionBySet (𝓞 (P.E s))
    (Over.mk (specMap (ringOfIntegersIncl hFT)) ⟶ G.principal.group) I
  let V := Submodule.torsionBySet (𝓞 (P.E s))
    (Over.mk (complexBase F.val.toRingHom) ⟶ G.principal.group) I
  ∃ e : U ≃ₗ[𝓞 (P.E s)] V, (∀ x : U, (e x).val.left = complexBase T.val.toRingHom ≫ x.val.left) ∧
    Nat.card U = I.absNorm

/-- Integral coordinates of the specified quotient kernel supply an order-linear
identification on actual sections, with the full marked cardinality. -/
theorem MarkedPrincipalCMStage.IsIntegralIdealQuotient.fullIntegralIdealTorsion
    {T : IntermediateField ℚ ℂ} {hFT : F ≤ T} {I : Ideal (𝓞 (P.E s))} (hI : I ≠ ⊥)
    {Y : Over (Spec (.of (𝓞 F)))} [IsAbelianScheme Y] [ModuleObj (𝓞 (P.E s)) Y]
    {q : G.principal.group ⟶ Y} {r : Y ⟶ G.principal.group}
    (full : G.IsIntegralIdealQuotient I q r) {B : CommAlgCat (𝓞 F)}
    {j : specOver (𝓞 F) B ⟶ G.principal.group}
    (points : IntegralKernelPointsOver hFT q B j) : G.HasFullIntegralIdealTorsion hFT I := by
  let := G.action
  let inc := specMap (ringOfIntegersIncl hFT)
  let c := complexBase T.val.toRingHom
  let base : Over.mk (complexBase F.val.toRingHom) ⟶ Over.mk inc :=
    Over.homMk c (ModelDescent.spMap_comp_eq rfl)
  let res : (Over.mk inc ⟶ G.principal.group) →ₗ[𝓞 (P.E s)]
      (Over.mk (complexBase F.val.toRingHom) ⟶ G.principal.group) :=
    { toFun := (base ≫ ·), map_add' := fun _ _ ↦ AddMonObj.comp_add ..,
      map_smul' := fun _ _ ↦ ModuleObj.comp_smul .. }
  have : IsDominant c := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 (by
    let emb := T.val.toRingHom.comp (algebraMap (𝓞 T) T)
    change RingHom.ker emb ≤ _
    have inj : Function.Injective emb := fun _ _ h ↦ RingOfIntegers.ext (T.val.injective h)
    rw [(RingHom.injective_iff_ker_eq_bot _).mp inj]
    exact bot_le)⟩
  have : IsReduced (Over.mk inc).left := inferInstanceAs (IsReduced (Spec (.of (𝓞 T))))
  have inject : Function.Injective res := fun x y h ↦ Over.OverMorphism.ext
    (ext_of_isDominant_of_isSeparated G.principal.group.hom (x.w.trans y.w.symm) c (congrArg CommaMorphism.left h))
  let U := Submodule.torsionBySet (𝓞 (P.E s)) (Over.mk inc ⟶ G.principal.group) I
  let V := Submodule.torsionBySet (𝓞 (P.E s)) (Over.mk (complexBase F.val.toRingHom) ⟶ G.principal.group) I
  have mem (x) : res x ∈ V ↔ x ∈ U := by
    simp only [V, U, Submodule.mem_torsionBySet_iff, ← map_smul, map_eq_zero_iff res inject]
  let ev : U →ₗ[𝓞 (P.E s)] V := (res.comp U.subtype).codRestrict V fun x ↦ (mem x).mpr x.property
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rep, test, _⟩ := full
  have onto : Function.Surjective ev := by
    intro x
    have kill : x.val ≫ q = 0 := (test _).mpr ((rep _).mpr x.property)
    obtain ⟨g, ⟨hg, marked⟩, _⟩ := points x.val kill
    let t : Over.mk inc ⟶ specOver (𝓞 F) B := Over.homMk (specMap g) (ModelDescent.spMap_comp_eq hg)
    let y := t ≫ j
    have eqn : res y = x.val := Over.OverMorphism.ext marked
    exact ⟨⟨y, (mem y).mp (eqn ▸ x.property)⟩, Subtype.ext eqn⟩
  let e := LinearEquiv.ofBijective ev ⟨fun _ _ h ↦ Subtype.ext (inject (congrArg Subtype.val h)), onto⟩
  exact ⟨e, fun _ ↦ rfl, (Nat.card_congr e.toEquiv).trans (G.card_idealTorsion I hI)⟩

/-- Every nonzero ideal has a quotient on the given marked group. -/
def MarkedPrincipalCMStage.HasIntegralIdealQuotients (G : MarkedPrincipalCMStage P s F) : Prop :=
  ∀ (I : Ideal (𝓞 (P.E s))), I ≠ ⊥ →
    ∃ (Y : Over (Spec (.of (𝓞 F)))) (_ : IsAbelianScheme Y) (_ : ModuleObj (𝓞 (P.E s)) Y)
      (q : G.principal.group ⟶ Y) (r : Y ⟶ G.principal.group), G.IsIntegralIdealQuotient I q r

/-- The marked group represents every integral CM ideal quotient, with the same kernel
and quotient after passage to each completed ring of integers. -/
theorem MarkedPrincipalCMStage.integralIdealQuotients : G.HasIntegralIdealQuotients := by
  intro I hI
  let R := 𝓞 F
  let A := G.principal.group
  let := G.action
  obtain ⟨Y, ab, ord, q, r, lq, lr, fq, fr, qr, rq, ker⟩ := exists_integralIdealQuotient A I hI
  obtain ⟨B, j, _, _, fin, flat, closed, _, rep, _, _, loc⟩ := G.completedIdealKernels I hI
  have test {T : Over (Spec (.of R))} (x : T ⟶ A) : x ≫ q = 0 ↔ ∃ y, y ≫ j = x := (ker x).trans (rep x).symm
  refine ⟨Y, ab, ord, q, r, B, j, lq, lr, fq, fr, qr, rq, fin, flat, closed, rep, test, ?_, ?_⟩
  · intro Z _ _ f _ kill
    apply existsUnique_linear_factor_of_isogeny q f
    intro T x hx
    obtain ⟨u, rfl⟩ := (test x).mp hx
    rw [Category.assoc, kill, AddMonObj.comp_zero]
  · intro w
    let V := w.adicCompletionIntegers F
    let b := specMap (algebraMap R V)
    let q' := (Over.pullback b).map q
    obtain ⟨linear, isog, tors⟩ := idealQuotient_pullback q ker b
    obtain ⟨i, hi, mem, _, free, rank, pb⟩ := loc w
    have localTest {T : Over (Spec (.of V))} (x : T ⟶ (Over.pullback b).obj A) :
        x ≫ q' = 0 ↔ ∃ y, y ≫ i = x := (tors x).trans (mem x).symm
    refine ⟨i, hi, linear, isog, mem, free, rank, localTest, ?_, pb⟩
    intro Z _ _ f _ kill
    apply existsUnique_linear_factor_of_isogeny q' f
    intro T x hx
    obtain ⟨u, rfl⟩ := (localTest x).mp hx
    rw [Category.assoc, kill, AddMonObj.comp_zero]

end ERH.VacuumDescent.CubicalFibreModel

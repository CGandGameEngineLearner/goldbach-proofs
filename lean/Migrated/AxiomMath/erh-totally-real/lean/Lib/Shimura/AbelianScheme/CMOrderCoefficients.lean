import Lib.Shimura.AbelianScheme.LinearModelCoefficients

/-! # Descent of a full order action to finitely many coefficients

Once the underlying abelian scheme spreads out, the action of a finite free
order spreads on the same model after adjoining finitely many coefficients.
Only the endomorphisms of an integral basis need coefficients. The ring and
group laws can be tested on the original schematically dense fibre. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
namespace New.ModelDescent

section Additive
variable {S T : Scheme.{0}} {b : T ⟶ S} {A : Over S} [AddObj A] {X : Over T} [AddObj X]

/-- The cartesian square preserves the underlying additive group. -/
abbrev AdditiveModelChange (b : T ⟶ S) (p : (Over.map b).obj X ⟶ A) :=
  IsGroupBaseChange (R := ℤ) b p

private abbrev points {p : (Over.map b).obj X ⟶ A} (h : AdditiveModelChange b p) {Y : Over T} :
    (Y ⟶ X) ≃+ ((Over.map b).obj Y ⟶ A) := h.pointEquiv.toAddEquiv

private theorem cart {p : (Over.map b).obj X ⟶ A} (h : AdditiveModelChange b p) :
    IsPullback p.left X.hom A.hom b := h.isPullback

theorem additiveChange_of_add {p : (Over.map b).obj X ⟶ A}
    (sq : IsPullback p.left X.hom A.hom b)
    (add : ∀ {Y : Over T} (x y : Y ⟶ X), (Over.map b).map (x + y) ≫ p =
      (Over.map b).map x ≫ p + (Over.map b).map y ≫ p) : AdditiveModelChange b p := by
  refine ⟨sq, ?_⟩
  intro Y
  let f : (Y ⟶ X) →+ ((Over.map b).obj Y ⟶ A) := AddMonoidHom.mk' (fun x ↦ (Over.map b).map x ≫ p) add
  exact ⟨f.map_add, fun n x ↦ map_zsmul f n x⟩

/-- Forget the order action while retaining the same cartesian additive group. -/
theorem AdditiveModelChange.of_linear {O : Type} [Ring O] [ModuleObj O X] [ModuleObj O A]
    {p : (Over.map b).obj X ⟶ A} (h : IsGroupBaseChange (R := O) b p) : AdditiveModelChange b p :=
  additiveChange_of_add h.isPullback fun x y ↦ h.pointEquiv.map_add x y

private theorem factorAdditive {U : Scheme.{0}} (b : T ⟶ U) (c : U ⟶ S) {d : T ⟶ S}
    (eq : b ≫ c = d) {p : (Over.map d).obj X ⟶ A} (h : AdditiveModelChange d p) :
    ∃ u : (Over.map b).obj X ⟶ (Over.pullback c).obj A, AdditiveModelChange b u ∧
      u.left ≫ pullback.fst A.hom c = p.left := by
  obtain ⟨u, hu, fac⟩ := factor_linear_base_change b c eq h
  exact ⟨u, AdditiveModelChange.of_linear hu, fac⟩

end Additive

/-- Construct the module structure on an integral scheme from extensions of
the scalar endomorphisms on a dense base change. -/
theorem action_of_extensions {S T : Scheme.{0}} {b : T ⟶ S}
    [QuasiCompact b] [IsSchemeTheoreticallyDominant b] {O : Type} [Ring O]
    {A : Over S} [IsAbelianScheme A] {X : Over T} [AddObj X] [ModuleObj O X]
    {p : (Over.map b).obj X ⟶ A} (hp : AdditiveModelChange b p)
    (f : O → (A ⟶ A)) (hf : ∀ c, p ≫ f c = (Over.map b).map (c • 𝟙 X) ≫ p) :
    ∃ _ : ModuleObj O A, IsGroupBaseChange (R := O) b p := by
  have extp (u v : A ⟶ A) (eq : p ≫ u = p ≫ v) : u = v := by
    have : IsSchemeTheoreticallyDominant p.left := .of_isPullback (cart hp).flip
    exact Over.OverMorphism.ext (hom_ext_of_dominant A.hom (u.w.trans v.w.symm) p.left
      (congrArg CommaMorphism.left eq))
  have comp {Y : Over T} (x : Y ⟶ X) (c : O) :
      (points hp) x ≫ f c = (points hp) (c • x) := by
    change ((Over.map b).map x ≫ p) ≫ f c = (Over.map b).map (c • x) ≫ p
    rw [Category.assoc, hf, ← Category.assoc, ← Functor.map_comp, ModuleObj.comp_smul, Category.comp_id]
  have add {Y : Over T} (x y : (Over.map b).obj Y ⟶ A) (c : O) :
      (x + y) ≫ f c = x ≫ f c + y ≫ f c := by
    obtain ⟨x, rfl⟩ := (points hp).surjective x
    obtain ⟨y, rfl⟩ := (points hp).surjective y
    rw [← (points hp).map_add, comp, comp, comp, smul_add, (points hp).map_add]
  have additive (c : O) : IsAdditive (f c) := by
    apply isAdditive_of_universal
    have : Flat (A ⊗ A).hom := inferInstanceAs (Flat (pullback.fst A.hom A.hom ≫ A.hom))
    apply over_ext b
    simp only [← Category.assoc, comp_add, add]
  have atId (c : O) : p ≫ f c = (points hp) (c • 𝟙 X) := hf c
  have idp : (points hp) (𝟙 X) = p := by change (Over.map b).map (𝟙 X) ≫ p = p; simp
  have one : f 1 = 𝟙 A := extp _ _ (by rw [atId, one_smul, idp, Category.comp_id])
  have zero : f 0 = 0 := extp _ _ (by rw [atId, zero_smul, map_zero, comp_zero])
  have sum (c d : O) : f (c + d) = f c + f d := extp _ _ (by
    rw [atId, comp_add, atId, atId, add_smul, map_add])
  have mul (c d : O) : f (c * d) = f d ≫ f c := extp _ _ (by
    rw [atId, ← Category.assoc, atId, comp, mul_smul])
  let act : ModuleObj O A := {
    homModule Y := {
      smul c x := x ≫ f c
      one_smul x := by change x ≫ f 1 = x; rw [one, Category.comp_id]
      mul_smul c d x := by change x ≫ f (c * d) = (x ≫ f d) ≫ f c; rw [mul, Category.assoc]
      smul_zero c := by have := additive c; exact AddMonObj.zero_comp _
      smul_add c x y := by have := additive c; exact add_comp x y _
      zero_smul x := by change x ≫ f 0 = 0; rw [zero, comp_zero]
      add_smul c d x := by change x ≫ f (c + d) = _; rw [sum, comp_add]; rfl }
    comp_smul _ _ _ := (Category.assoc _ _ _).symm }
  refine ⟨act, (cart hp), fun {Y} ↦ ⟨(points hp).map_add, ?_⟩⟩
  intro c x
  exact (comp x c).symm

/-- On the finite-type model of the underlying additive group, extend the
action of the whole order over a finite-type coefficient ring. The marked
square has the original group and original specialization map. -/
theorem exists_order_action_coefficients {D V O ι : Type} [CommRing D] [CommRing V] [Algebra D V]
    [CommRing O] [Fintype ι] (basis : Module.Basis ι ℤ O)
    (A : Over (Spec (.of D))) [IsAbelianScheme A]
    {X : Over (Spec (.of V))} [AddObj X] [ModuleObj O X]
    {p : (Over.map (specMap (algebraMap D V))).obj X ⟶ A} (hp : AdditiveModelChange _ p) :
    ∃ (R : Subalgebra D V) (_ : R.FG),
      let G := (Over.pullback (specMap (algebraMap D R))).obj A
      ∃ (_ : ModuleObj O G) (u : (Over.map (specMap R.val.toRingHom)).obj X ⟶ G),
        IsGroupBaseChange (R := O) _ u ∧
          u.left ≫ pullback.fst A.hom (specMap (algebraMap D R)) = p.left := by
  classical
  let a := algebraMap D V
  let m (i : ι) := (basis i) • 𝟙 X
  have comm (i : ι) : (m i).left ≫ p.left ≫ A.hom = X.hom ≫ specMap a := by
    rw [p.w]; exact Over.w_assoc (m i) _
  choose s hs using fun i ↦ comparison_map A A X p.left ((m i).left ≫ p.left)
    (cart hp) ((Category.assoc ..).trans (comm i))
  let t := Finset.univ.biUnion s
  let R := Algebra.adjoin D (t : Set V)
  let G := (Over.pullback (specMap (algebraMap D R))).obj A
  let b := specMap R.val.toRingHom
  obtain ⟨u, hu, up⟩ := factorAdditive b (specMap (algebraMap D R))
    (spMap_comp_eq R.val.comp_algebraMap) hp
  have : IsSchemeTheoreticallyDominant b := isSchemeTheoreticallyDominant_specMap _ Subtype.val_injective
  let extendsScalar (c : O) (v : G ⟶ G) := u ≫ v = (points hu) (c • 𝟙 X)
  have basis_ext (i : ι) : ∃ v : G ⟶ G, extendsScalar (basis i) v := by
    have mem (x : V) (hx : x ∈ s i) : x ∈ R.val.toRingHom.range :=
      ⟨⟨x, Algebra.subset_adjoin (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)⟩, rfl⟩
    obtain ⟨v,hv⟩ := hs i R R.val.toRingHom (algebraMap D R) (algebraMap D R) Subtype.val_injective
      R.val.comp_algebraMap R.val.comp_algebraMap mem G G _ _ u.left ((m i).left ≫ u.left)
      (.of_hasPullback _ _) (.of_hasPullback _ _) up (by rw [Category.assoc, up]) u.w
      (by rw [Category.assoc, u.w]; exact Over.w_assoc (m i) _)
    exact ⟨v, Over.OverMorphism.ext hv⟩
  let scalars : Submodule ℤ O := {
    carrier := {c | ∃ v, extendsScalar c v}
    zero_mem' := ⟨0, by simp [extendsScalar]⟩
    add_mem' := by
      rintro c d ⟨f,hf⟩ ⟨g,hg⟩
      exact ⟨f + g, by simp only [extendsScalar, comp_add, hf, hg, add_smul, map_add]⟩
    smul_mem' := by
      rintro n c ⟨f,hf⟩
      exact ⟨n • f, by
        change u ≫ (n • f) = (points hu) ((n • c) • 𝟙 X)
        rw [AddGrpObj.comp_zsmul, hf, smul_assoc, map_zsmul]⟩ }
  have top : scalars = ⊤ := top_unique (by
    rw [← basis.span_eq]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact basis_ext i))
  have all (c : O) : ∃ f : G ⟶ G, extendsScalar c f :=
    (show c ∈ scalars from top ▸ Submodule.mem_top)
  choose f hf using all
  obtain ⟨act, hact⟩ := action_of_extensions hu f hf
  exact ⟨R, Subalgebra.fg_adjoin_finset _, act, u, hact, up⟩

end New.ModelDescent

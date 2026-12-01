import Lib.GroupScheme.Raynaud.RationalPeriods
import New.Derivatives.Vacuum.MarkedCMTorsion
import New.Derivatives.Vacuum.MarkedGenericFibre
import New.Derivatives.Vacuum.PrincipalThetaGraphDescent

/-! # Ideal torsion of the marked group over the integral valuation ring -/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Space NumberField
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}

/-- Over the place valuation ring, the subgroup killed by a nonzero ideal is
free of rank one over the quotient order. The integral extension of the marked
uniformisation gives a period lattice of the full CM degree. -/
theorem MarkedPrincipalCMStage.integralIdealTorsionEquiv {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (I : Ideal (𝓞 (P.E s))) (hI : I ≠ ⊥) :
    letI := G.action
    let f := integralBase F.val.toRingHom p
    let A := (Over.pullback f).obj G.principal.group
    Nonempty (Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of (embValRing (p := p))))) ⟶ A) I
      ≃ₗ[𝓞 (P.E s)] 𝓞 (P.E s) ⧸ I) := by
  let := G.action
  let B := G.principal.model G.parallelogram
  let : ModuleObj (𝓞 (P.E s)) B.group := G.action
  obtain ⟨π, cart, _⟩ := exists_integralReadingProjection (R := 𝓞 (P.E s)) F.val.toRingHom B p
  let u := New.Variety.uniformisationOfComplexFibre cart G.uniformisation
  apply u.nonempty_idealTorsionEquiv _ I hI
  rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_unit, mul_one, finrank_eq_two_mul_card_infinitePlace]

/-- Restrict the given finite adelic marking to the points annihilated by
an ideal. Its action on labels is the original marked exponential. -/
theorem MarkedPrincipalCMStage.adelicIdealTorsionEquiv {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (I : Ideal (𝓞 (P.E s))) (hI : I ≠ ⊥) :
    let M := G.principal.model G.parallelogram
    letI : ModuleObj (𝓞 (P.E s)) M.group := G.action
    ∃ e : Submodule.torsionBySet (𝓞 (P.E s)) (AdelicTorsion (P.E s) Unit) I ≃ₗ[𝓞 (P.E s)]
      Submodule.torsionBySet (𝓞 (P.E s)) (Over.mk (complexBase F.val.toRingHom) ⟶ M.group) I,
      ∀ t, (e t).val = markedTorsionPoint (M := M) G.uniformisation G.lattice t.val := by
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
  let send : U →ₗ[𝓞 (P.E s)] V := (f.comp U.subtype).codRestrict V fun x ↦ (mem x).mpr x.property
  have onto : Function.Surjective send := by
    rintro ⟨y, hy⟩
    have hy' := (Submodule.mem_torsionBySet_iff _ _).mp hy ⟨(I.absNorm : 𝓞 (P.E s)), I.absNorm_mem⟩
    have hyN : I.absNorm • y = 0 := by simpa only [Nat.cast_smul_eq_nsmul] using hy'
    have inRange : y ∈ f.range :=
      (mem_range_markedTorsionLinear_iff (M := M) G.uniformisation G.lattice G.cm_marked y).mpr
        ⟨I.absNorm, by simpa using hI, hyN⟩
    obtain ⟨x, rfl⟩ := inRange
    exact ⟨⟨x, (mem x).mp hy⟩, rfl⟩
  exact ⟨LinearEquiv.ofBijective send ⟨fun _ _ h ↦ Subtype.ext (injective (congrArg Subtype.val h)), onto⟩, fun _ ↦ rfl⟩

/-- Every finite adelic ideal label extends as a unique integral point on the
given place model. Its generic fibre is its prescribed point in the theta marking. -/
theorem MarkedPrincipalCMStage.integralAdelicIdealTorsion {F : IntermediateField ℚ ℂ} [NumberField F]
    (G : MarkedPrincipalCMStage P s F) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (I : Ideal (𝓞 (P.E s))) (hI : I ≠ ⊥) :
    let σ := F.val.toRingHom
    let B := G.principal.model G.parallelogram
    let R := embValRing (p := p)
    let v := integralBase σ p
    let A := (Over.pullback v).obj B.group
    letI : ModuleObj (𝓞 (P.E s)) B.group := G.action
    letI : ModuleObj (𝓞 (P.E s)) A := New.instModuleObjObjOverSchemePullback (A := B.group) v
    let U := Submodule.torsionBySet (𝓞 (P.E s)) (AdelicTorsion (P.E s) Unit) I
    let T := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of R))) ⟶ A) I
    let j := CategoryTheory.Limits.pullback.fst B.group.hom v
    ∃ e : U ≃ₗ[𝓞 (P.E s)] T, ∀ t x, x = e t ↔
      ValuativeArc.genericPt (O := R) ≫ x.val.left ≫ j =
        (markedTorsionPoint (M := B) G.uniformisation G.lattice t.val).left := by
  let σ := F.val.toRingHom
  let B := G.principal.model G.parallelogram
  let R := embValRing (p := p)
  let v := integralBase σ p
  let A := (Over.pullback v).obj B.group
  let := G.action
  let : ModuleObj (𝓞 (P.E s)) B.group := G.action
  let g := ValuativeArc.genericPt (O := R)
  let i : (Over.map v).obj (Over.mk g) ≅ Over.mk (complexBase σ) :=
    Over.isoMk (Iso.refl _) (by change 𝟙 _ ≫ complexBase σ = g ≫ v; rw [Category.id_comp]; exact ((Spec.map_comp _ _).symm : specMap embValRing.subtype ≫ integralBase σ p = complexBase σ).symm)
  let a : (𝟙_ (Over (Spec (.of R))) ⟶ A) →ₗ[𝓞 (P.E s)] (Over.mk g ⟶ A) := {
    toFun := (CategoryTheory.SemiCartesianMonoidalCategory.toUnit (Over.mk g) ≫ ·)
    map_add' := fun _ _ ↦ comp_add ..
    map_smul' := fun _ _ ↦ ModuleObj.comp_smul .. }
  let b : ((Over.map v).obj (Over.mk g) ⟶ B.group) ≃ₗ[𝓞 (P.E s)] (Over.mk (complexBase σ) ⟶ B.group) := {
    toFun := (i.inv ≫ ·), invFun := (i.hom ≫ ·)
    left_inv := fun _ ↦ by simp
    right_inv := fun _ ↦ by simp
    map_add' := fun _ _ ↦ comp_add ..
    map_smul' := fun _ _ ↦ ModuleObj.comp_smul .. }
  let ev := (LinearEquiv.ofBijective a (bijective_restrict_genericPt (A := A))).trans
    ((New.Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := B.group) v).pointEquiv.trans b)
  have read (x : 𝟙_ (Over (Spec (.of R))) ⟶ A) :
      (ev x).left = g ≫ x.left ≫ CategoryTheory.Limits.pullback.fst B.group.hom v := by
    simp [ev, a, b, i, New.IsGroupBaseChange.pointEquiv_apply, Category.assoc]
  let K := Submodule.torsionBySet (𝓞 (P.E s)) (Over.mk (complexBase σ) ⟶ B.group) I
  let T := Submodule.torsionBySet (𝓞 (P.E s)) (𝟙_ (Over (Spec (.of R))) ⟶ A) I
  have mem (x) : ev x ∈ K ↔ x ∈ T := by
    simp only [K, T, Submodule.mem_torsionBySet_iff, ← map_smul, map_eq_zero_iff ev ev.injective]
  let restriction : T ≃ₗ[𝓞 (P.E s)] K :=
    { ev.toEquiv.subtypeEquiv (fun x ↦ (mem x).symm) with
      map_add' := fun _ _ ↦ Subtype.ext (map_add ev _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul ev _ _) }
  obtain ⟨f, eqn⟩ := G.adelicIdealTorsionEquiv I hI
  refine ⟨f.trans restriction.symm, fun t x ↦ ?_⟩
  change x = restriction.symm (f t) ↔ g ≫ x.val.left ≫ _ = _
  rw [← read, ← eqn]
  apply restriction.toEquiv.eq_symm_apply.trans
  exact ⟨fun h ↦ congrArg (fun y : K ↦ y.val.left) h,
    fun h ↦ Subtype.ext (Over.OverMorphism.ext h)⟩

end ERH.VacuumDescent.CubicalFibreModel

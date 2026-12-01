import Lib.Shimura.AbelianScheme.CMGeometricDivision
import New.Derivatives.Vacuum.CMPhysicalDivisionAction
import New.Derivatives.Vacuum.PhysicalCMNumberFieldModel

/-! # The Galois action on division points of the marked number-field model -/

noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory New New.Space New.Variety NumberField Filter
open ERH.VacuumDescent.CubicalFibreModel
open scoped Topology
namespace ERH.CMReduction

private def torsionEquiv {O A B : Type} [CommRing O] [AddCommGroup A] [AddCommGroup B]
    [Module O A] [Module O B] (e : A ≃ₗ[O] B) (m : ℕ) :
    Submodule.torsionBy O A (m : O) ≃ₗ[O] Submodule.torsionBy O B (m : O) where
  toFun x := ⟨e x, by
    change (m : O) • e x.1 = 0
    rw [← map_smul, show (m : O) • x.1 = 0 from x.2, map_zero]⟩
  invFun x := ⟨e.symm x, by
    change (m : O) • e.symm x.1 = 0
    rw [← map_smul, show (m : O) • x.1 = 0 from x.2, map_zero]⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : Parameters k) (s : ℕ)

/-- The geometric Cartesian marking identifies torsion on complex points with
division points of the chosen number-field model. -/
def divisionEquiv_of_complex_fibre {K : IntermediateField ℚ ℂ} {O : Type} [CommRing O]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj O X]
    {C : Over (Spec (.of ℂ))} [IsAbelianScheme C] [ModuleObj O C]
    {π : (Over.map (specMap K.val.toRingHom)).obj C ⟶ X}
    (hp : IsGroupBaseChange (R := O) _ π) (m : ℕ) :
    Submodule.torsionBy O (ComplexPoint C) (m : O) ≃ₗ[O] divisionPoints X ℂ m := by
  let σ := K.val.toRingHom
  let i : Over.mk (specMap σ) ≅ (Over.map (specMap σ)).obj (𝟙_ (Over (Spec (.of ℂ)))) :=
    Over.isoMk (Iso.refl _) (by simp)
  let b : ((Over.map (specMap σ)).obj (𝟙_ (Over (Spec (.of ℂ)))) ⟶ X) ≃ₗ[O]
      (Over.mk (specMap σ) ⟶ X) :=
    { toFun := fun t ↦ i.hom ≫ t, invFun := fun t ↦ i.inv ≫ t,
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp,
      map_add' := fun _ _ ↦ comp_add .., map_smul' := fun _ _ ↦ ModuleObj.comp_smul .. }
  exact torsionEquiv (hp.pointEquiv.trans b) m

/-- The Cartesian marking identifies the complex points killed by the level
with the scheme-valued division points of the descended group over ℂ. -/
def markedDivisionEquiv {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p) (m : ℕ) :
    physicalDivision P s m ≃ₗ[𝓞 (P.E s)] divisionPoints X ℂ m :=
  divisionEquiv_of_complex_fibre hp m

/-- For any algebraic closure of the descended field the finite-level
representation is scalar and its kernel is open. The action is induced
by the field automorphisms on the source of the scheme-valued point. -/
theorem physicalDivision_galois {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) X.hom)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (m : ℕ) (hm : 0 < m) :
    (∀ σ : Gal(L/K), ∃ c : 𝓞 (P.E s), ∀ x, divisionGalois X m σ x = c • x) ∧
    (∀ᶠ σ : Gal(L/K) in 𝓝 1, divisionGalois (O := 𝓞 (P.E s)) X m σ = 1) := by
  let O := 𝓞 (P.E s)
  let E := markedDivisionEquiv P s hp m
  obtain ⟨j,bij,cont⟩ := division_embedding_and_open_kernel (L := L) (O := O) X dim m hm
  let e := (LinearEquiv.ofBijective _ bij).trans E.symm
  refine ⟨fun g ↦ ?_,cont⟩
  obtain ⟨c,hc,_⟩ := physicalDivision_scalar P s m hm (e.conj (divisionGalois X m g))
  exact ⟨c,fun x ↦ e.injective (by
    have eqn : e ((divisionGalois X m g) (e.symm (e x))) = c • e x := hc (e x)
    rwa [e.symm_apply_apply, ← map_smul] at eqn)⟩

/-- The abelian scheme and the order-linear complex identification in this
representation theorem are supplied by descent of the physical half-ideal. -/
theorem exists_physicalDivision_abelian_galois :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (X : Over (Spec (.of K)))
      (_ : IsAbelianScheme X) (_ : ModuleObj (𝓞 (P.E s)) X)
      (p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X),
      IsGroupBaseChange (R := 𝓞 (P.E s)) _ p ∧
      ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (m : ℕ), 0 < m →
        (∀ g h : Gal(L/K), Commute (divisionGalois (O := 𝓞 (P.E s)) X m g) (divisionGalois X m h)) ∧
        (∀ᶠ g : Gal(L/K) in 𝓝 1, divisionGalois (O := 𝓞 (P.E s)) X m g = 1) := by
  obtain ⟨K,_,X,_,_,p,hp,dim⟩ := exists_cmVariety_numberField_fibre P s
  refine ⟨K,inferInstance,X,inferInstance,inferInstance,p,hp,fun L _ _ _ m hm ↦ ?_⟩
  obtain ⟨scalar,cont⟩ := physicalDivision_galois P s hp dim L m hm
  refine ⟨fun g h ↦ ?_,cont⟩
  obtain ⟨c,hc⟩ := scalar g
  obtain ⟨d,hd⟩ := scalar h
  apply LinearMap.ext
  intro x
  change divisionGalois X m g (divisionGalois X m h x) = divisionGalois X m h (divisionGalois X m g x)
  simp only [hc, hd, smul_comm c d]

end ERH.CMReduction

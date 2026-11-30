import Lib.Shimura.AbelianScheme.CMModuliDescent
import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-! # Fields of definition of division points on a marked abelian variety -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped MonoidalCategory

namespace New.Uniformisation

/-- The conjugates of a division point project into the same finite division group. -/
theorem finite_orbit_of_division {K : IntermediateField ℚ ℂ}
    {O : Type} [Ring O] {Y : Over (Spec (.of ℂ))} [IsAbelianScheme Y] [ModuleObj O Y]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj O X]
    {p : (Over.map (specMap K.val.toRingHom)).obj Y ⟶ X}
    (hp : IsGroupBaseChange (R := O) _ p) {V : Type} [FinComplexSpace V] (u : Uniformisation Y V)
    {m : ℕ} (hm : m ≠ 0) (q : ComplexPoint Y) (hq : m • q = 0) :
    (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦ specMap σ.toRingHom ≫ q.left ≫ p.left).Finite := by
  let a := specMap K.val.toRingHom
  let E := hp.pointEquiv (T := 𝟙_ _)
  let U := (Over.map a).obj (𝟙_ (Over (Spec (.of ℂ))))
  let y := E q
  let D := {z : ComplexPoint Y // m • z = 0}
  have : Finite D := Nat.finite_of_card_ne_zero ((u.card_torsion hm).trans_ne (pow_ne_zero _ hm))
  let images := fun z : D ↦ (E z.val).left
  change (Set.range fun σ : ℂ ≃ₐ[K] ℂ ↦ specMap σ.toRingHom ≫ y.left).Finite
  apply (Set.finite_range images).subset
  rintro _ ⟨σ, rfl⟩
  have fixes : specMap σ.toRingHom ≫ a = a := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact σ.commutes x
  let j : U ⟶ U := Over.homMk (specMap σ.toRingHom) (by simpa [U] using fixes)
  let z := E.symm (j ≫ y)
  have killed : m • z = 0 := by
    apply E.injective
    rw [map_nsmul, map_zero, E.apply_symm_apply, ← comp_nsmul]
    have hy : m • y = 0 := by change m • E q = 0; rw [← map_nsmul, hq, map_zero]
    rw [hy, comp_zero]
  exact ⟨⟨z, killed⟩, congrArg CommaMorphism.left (E.apply_symm_apply (j ≫ y))⟩

/-- Every division point on a uniformised number-field fibre is defined over a
finite extension of that field. Automorphisms preserve the finite division group. -/
theorem exists_numberField_point_of_division {K : IntermediateField ℚ ℂ} [NumberField K]
    {O : Type} [Ring O] {Y : Over (Spec (.of ℂ))} [IsAbelianScheme Y] [ModuleObj O Y]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj O X]
    {p : (Over.map (specMap K.val.toRingHom)).obj Y ⟶ X}
    (hp : IsGroupBaseChange (R := O) _ p) {V : Type} [FinComplexSpace V] (u : Uniformisation Y V)
    {m : ℕ} (hm : m ≠ 0) (q : ComplexPoint Y) (hq : m • q = 0) :
    ∃ (T : IntermediateField ℚ ℂ) (h : K ≤ T) (_ : NumberField T) (r : Spec (.of T) ⟶ X.left),
      r ≫ X.hom = specMap (IntermediateField.inclusion h).toRingHom ∧
      specMap T.val.toRingHom ≫ r = q.left ≫ p.left := by
  have lies : (q.left ≫ p.left) ≫ X.hom = specMap K.val.toRingHom := by
    simp [Category.assoc, Over.w p]
  obtain ⟨T, h, r, fin, base, eqn⟩ := ERH.CMReduction.exists_numberField_point_of_countable_orbit
    K X.hom (q.left ≫ p.left) lies (finite_orbit_of_division hp u hm q hq).countable
  exact ⟨T, h, ⟨⟩, r, base, eqn⟩

/-- Sections of a separated number-field or algebraically closed model are
detected by the specified extension of scalars. -/
theorem pullSection_injective {K : IntermediateField ℚ ℂ} {O : Type} [Ring O]
    {Y : Over (Spec (.of ℂ))} [AddObj Y] [ModuleObj O Y]
    {X : Over (Spec (.of K))} [AddObj X] [ModuleObj O X] [IsSeparated X.hom]
    {p : (Over.map (specMap K.val.toRingHom)).obj Y ⟶ X}
    (hp : IsGroupBaseChange (R := O) _ p) : Function.Injective hp.pullSection := by
  let a := specMap K.val.toRingHom
  have : IsDominant a := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 (by
    change RingHom.ker K.val.toRingHom ≤ _
    rw [(RingHom.injective_iff_ker_eq_bot _).mp K.val.injective]
    exact bot_le)⟩
  intro v w eq
  apply Over.OverMorphism.ext
  apply ext_of_isDominant_of_isSeparated (X := Spec (.of K)) (f := v.left) (g := w.left)
    X.hom ((Over.w v).trans (Over.w w).symm) a
  rw [← hp.pullSection_comp, ← hp.pullSection_comp, eq]

end New.Uniformisation

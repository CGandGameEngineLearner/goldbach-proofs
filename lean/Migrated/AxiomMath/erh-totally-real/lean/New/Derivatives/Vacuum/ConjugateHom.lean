import New.Derivatives.Vacuum.DualLatticeUniformisation

/-!
# The base change of a homomorphism, and lifts to uniformising spaces

Let `A'`, `B'` be base changes of group objects `A`, `B` along `b : S' ⟶ S` (for `b = Spec σ` with
`σ` an automorphism of `ℂ`: the conjugates). A morphism `ψ : A' ⟶ B'` is *a base change of*
`χ : A ⟶ B` when the square with the two projections commutes. Such a `ψ` is unique
(`baseChangeHom_ext`); it exists and is additive when `χ` is additive (`exists_baseChangeHom`);
base changes compose, and the multiple `n • ψ` is a base change of `n • χ`
(`baseChangeHom_nsmul`).

For uniformisations `v`, `v₂` of complex group objects `D`, `D₂` and an additive morphism
`g : D ⟶ D₂` there is a complex linear map `F` of the uniformising spaces with
`v₂ (F a) = v a ≫ g` (`exists_lift`).

These are used to carry identities between morphisms from one complex embedding to the
conjugates (`erh/designs/t4-p1-dual-model-and-hodge-pairing-erh-14.md` §22).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety New.Space Complex
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

section BaseChange

open CartesianMonoidalCategory

variable {S S' : Scheme} {b : S' ⟶ S} {O : Type} [Ring O] {A' : Over S'}
  {A : Over S} [AddObj (S := S') A'] [AddObj (S := S) A] [ModuleObj O A'] [ModuleObj O A]
  {p : (Over.map b).obj A' ⟶ A}
  {B' : Over S'} {B : Over S} [AddObj (S := S') B'] [AddObj (S := S) B] [ModuleObj O B']
  [ModuleObj O B] {q : (Over.map b).obj B' ⟶ B}

omit [AddObj A'] [AddObj A] [ModuleObj O A'] [ModuleObj O A] in
/-- A morphism between base changes is determined by the morphism it covers. -/
theorem baseChangeHom_ext (h' : IsGroupBaseChange (A := B) (B := B') b q) {ψ ψ' : A' ⟶ B'}
    {χ : A ⟶ B} (hψ : ψ.left ≫ q.left = p.left ≫ χ.left)
    (hψ' : ψ'.left ≫ q.left = p.left ≫ χ.left) : ψ = ψ' :=
  Over.OverMorphism.ext (h'.isPullback.hom_ext (hψ.trans hψ'.symm)
    ((Over.w ψ).trans (Over.w ψ').symm))

/-- **The base change of an additive morphism exists and is additive.** -/
theorem exists_baseChangeHom (h : IsGroupBaseChange (A := A) (B := A') b p)
    (h' : IsGroupBaseChange (A := B) (B := B') b q) (χ : A ⟶ B) [IsAdditive χ] :
    ∃ ψ : A' ⟶ B', IsAdditive ψ ∧ ψ.left ≫ q.left = p.left ≫ χ.left := by
  obtain ⟨ψ, h_def⟩ := h'.pointEquiv.surjective (p ≫ χ)
  have hψ {T : Over S'} (u : T ⟶ A') : h'.pointEquiv (u ≫ ψ) = h.pointEquiv u ≫ χ := by
    calc h'.pointEquiv (u ≫ ψ) = (Over.map b).map u ≫ h'.pointEquiv ψ := by
          simp [IsGroupBaseChange.pointEquiv_apply]
      _ = (Over.map b).map u ≫ p ≫ χ := by rw [h_def]
      _ = h.pointEquiv u ≫ χ := by rw [IsGroupBaseChange.pointEquiv_apply, Category.assoc]
  have h_universal : (fst A' A' + snd A' A') ≫ ψ = fst A' A' ≫ ψ + snd A' A' ≫ ψ := by
    simp [← h'.pointEquiv.apply_eq_iff_eq, hψ, add_comp]
  refine ⟨ψ, isAdditive_of_universal h_universal, ?_⟩
  have h1 := congrArg CommaMorphism.left h_def
  rwa [IsGroupBaseChange.pointEquiv_apply] at h1

omit [AddObj A'] [AddObj A] [ModuleObj O A'] [ModuleObj O A] in
/-- The multiple of a base change is a base change of the multiple. -/
theorem baseChangeHom_nsmul
    (h' : IsGroupBaseChange (A := B) (B := B') b q) {ψ : A' ⟶ B'} {χ : A ⟶ B}
    (hψ : ψ.left ≫ q.left = p.left ≫ χ.left) (n : ℕ) :
    (n • ψ).left ≫ q.left = p.left ≫ (n • χ).left := by
  have h0 : h'.pointEquiv ψ = p ≫ χ := by
    apply Over.OverMorphism.ext
    rw [IsGroupBaseChange.pointEquiv_apply]
    exact hψ
  have h1 : h'.pointEquiv (n • ψ) = p ≫ (n • χ) := by
    rw [map_nsmul, h0]
    induction n with
    | zero => simp
    | succ k ih => rw [succ_nsmul, succ_nsmul, comp_add, ih]
  have h2 := congrArg CommaMorphism.left h1
  rwa [IsGroupBaseChange.pointEquiv_apply] at h2

end BaseChange

section Lift

variable {D D₂ : Over (Spec (CommRingCat.of ℂ))} [AddObj D] [AddObj D₂] {W W₂ : Type}
  [FinComplexSpace W] [FinComplexSpace W₂]

/-- **An additive morphism lifts to a complex linear map of the uniformising spaces.** -/
theorem exists_lift (g : D ⟶ D₂) [IsAdditive g] (v : Uniformisation D W)
    (v₂ : Uniformisation D₂ W₂) :
    ∃ F : W →L[ℂ] W₂, ∀ a, v₂.expMap (F a) = v.expMap a ≫ g := by
  let c : (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ D) →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ D₂) :=
    { toFun := fun y ↦ y ≫ g
      map_zero' := AddMonObj.zero_comp _
      map_add' := fun _ _ ↦ AddMonObj.add_comp _ _ _ }
  let γ : W →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ D₂) := c.comp v.expMap
  have hγ : HolomorphicAt (atGeneric γ) 0 := by
    have h_fun : atGeneric γ = fun a ↦ atGeneric v.expMap a ≫ g.left := rfl
    rw [h_fun]
    exact (v.holomorphicAt 0).comp_hom g.left
  obtain ⟨F, hF⟩ := v₂.universal γ hγ
  exact ⟨F, fun a ↦ hF a⟩

end Lift

end ERH.VacuumDescent.CubicalFibreModel

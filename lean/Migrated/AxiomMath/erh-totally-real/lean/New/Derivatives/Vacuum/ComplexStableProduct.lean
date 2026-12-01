import New.Derivatives.Vacuum.StableProductComplexFibre

/-!
# Node (S) from an additive isomorphism of iterated products of complex abelian varieties

`ERH.BottomCMModelFamily.faltingsHeight_eq_finrank_mul_of_complex_stableProductIso`: let `X_s`,
`X_0` be complex group schemes of which the stage model `A_s` and the bottom model `M.A Φ_vac`
are integral models (at embeddings `σ_s`, `σ_bot` of their fields of definition). If for some
`m > 0` there is an additive isomorphism of complex group schemes

> `X_s^m ≅ X_0^{[P.E s : P.F] m}` (iterated products over `Spec ℂ`),

then `faltingsHeight A_s = [P.E s : P.F] · M.height Φ_vac`. This is the form in which the
complex uniformisation supplies `h_serre`: the isomorphism is the one induced on complex tori by
`ERH.VacuumDescent.halfIdeal_stableProduct`.

Two general facts are proved on the way:

* `New.isPullback_of_bijective_points`: a morphism `p : X ⟶ A` over `b : S' ⟶ S` that induces
  bijections on `W`-points for every `W` over `S'` makes `X` the base change of `A`;
* `New.IsGroupBaseChange.tensor`, `New.IsGroupBaseChange.iterProd`: the product, and the iterated
  product, of base changes of group objects is a base change of group objects (the complex fibre
  of a product of models is the product of the complex fibres).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry CommRingCat NumberField

namespace New

/-- **A base change is detected on points.** If composition with `p : X ⟶ A` (over `b`) is a
bijection from the `W`-points of `X` to the `W`-points of `A`, for every `W` over `S'`, then the
square of `p` and `b` is cartesian. -/
theorem isPullback_of_bijective_points {S S' : Scheme.{0}} {b : S' ⟶ S} {A : Over S}
    {X : Over S'} (p : (Over.map b).obj X ⟶ A)
    (h : ∀ W : Over S', Function.Bijective fun x : W ⟶ X ↦ (Over.map b).map x ≫ p) :
    IsPullback p.left X.hom A.hom b := by
  have hw : p.left ≫ A.hom = X.hom ≫ b := Over.w p
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ ((h (Over.mk c.snd)).2 (Over.homMk c.fst c.condition)).choose.left) ?_ ?_ ?_⟩⟩
  · intro c
    have h1 := ((h (Over.mk c.snd)).2 (Over.homMk c.fst c.condition)).choose_spec
    exact congrArg CommaMorphism.left h1
  · intro c
    exact Over.w ((h (Over.mk c.snd)).2 (Over.homMk c.fst c.condition)).choose
  · intro c l hl₁ hl₂
    let l' : Over.mk c.snd ⟶ X := Over.homMk l hl₂
    have h1 := ((h (Over.mk c.snd)).2 (Over.homMk c.fst c.condition)).choose_spec
    have h2 : (Over.map b).map l' ≫ p = Over.homMk c.fst c.condition := by
      ext
      exact hl₁
    exact congrArg CommaMorphism.left ((h (Over.mk c.snd)).1 (h2.trans h1.symm))

/-- **The product of two base changes of group objects is a base change of group objects.** -/
theorem IsGroupBaseChange.tensor {S S' : Scheme.{0}} {b : S' ⟶ S} {A₁ A₂ : Over S} [AddObj A₁]
    [AddObj A₂] {X₁ X₂ : Over S'} [AddObj X₁] [AddObj X₂]
    {p₁ : (Over.map b).obj X₁ ⟶ A₁} {p₂ : (Over.map b).obj X₂ ⟶ A₂}
    (h₁ : IsGroupBaseChange (R := ℤ) b p₁) (h₂ : IsGroupBaseChange (R := ℤ) b p₂) :
    IsGroupBaseChange (R := ℤ) b
      (lift ((Over.map b).map (fst X₁ X₂) ≫ p₁) ((Over.map b).map (snd X₁ X₂) ≫ p₂) :
        (Over.map b).obj (X₁ ⊗ X₂) ⟶ A₁ ⊗ A₂) := by
  have hfst {U : Over S'} (x : U ⟶ X₁ ⊗ X₂) :
      ((Over.map b).map x ≫ lift ((Over.map b).map (fst X₁ X₂) ≫ p₁)
        ((Over.map b).map (snd X₁ X₂) ≫ p₂)) ≫ fst A₁ A₂ =
      (Over.map b).map (x ≫ fst X₁ X₂) ≫ p₁ := by
    rw [Category.assoc, lift_fst, Functor.map_comp, Category.assoc]
  have hsnd {U : Over S'} (x : U ⟶ X₁ ⊗ X₂) :
      ((Over.map b).map x ≫ lift ((Over.map b).map (fst X₁ X₂) ≫ p₁)
        ((Over.map b).map (snd X₁ X₂) ≫ p₂)) ≫ snd A₁ A₂ =
      (Over.map b).map (x ≫ snd X₁ X₂) ≫ p₂ := by
    rw [Category.assoc, lift_snd, Functor.map_comp, Category.assoc]
  refine ⟨isPullback_of_bijective_points _ fun W ↦ ⟨fun x y hxy ↦ ?_, fun f ↦ ?_⟩,
    fun {U} ↦ ?_⟩
  · -- injective: test on the two factors
    have e1 : x ≫ fst X₁ X₂ = y ≫ fst X₁ X₂ := h₁.pointEquiv.injective (by
      rw [h₁.pointEquiv_apply, h₁.pointEquiv_apply, ← hfst, ← hfst]
      exact congrArg (· ≫ fst A₁ A₂) hxy)
    have e2 : x ≫ snd X₁ X₂ = y ≫ snd X₁ X₂ := h₂.pointEquiv.injective (by
      rw [h₂.pointEquiv_apply, h₂.pointEquiv_apply, ← hsnd, ← hsnd]
      exact congrArg (· ≫ snd A₁ A₂) hxy)
    exact CartesianMonoidalCategory.hom_ext _ _ e1 e2
  · -- surjective: lift the two components
    refine ⟨lift (h₁.pointEquiv.symm (f ≫ fst A₁ A₂)) (h₂.pointEquiv.symm (f ≫ snd A₁ A₂)),
      CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · change ((Over.map b).map _ ≫ _) ≫ fst A₁ A₂ = f ≫ fst A₁ A₂
      rw [hfst, lift_fst, ← h₁.pointEquiv_apply, LinearEquiv.apply_symm_apply]
    · change ((Over.map b).map _ ≫ _) ≫ snd A₁ A₂ = f ≫ snd A₁ A₂
      rw [hsnd, lift_snd, ← h₂.pointEquiv_apply, LinearEquiv.apply_symm_apply]
  · -- additive on points
    obtain ⟨h_add₁, -⟩ := h₁.linear (U := U)
    obtain ⟨h_add₂, -⟩ := h₂.linear (U := U)
    have h_add (x y : U ⟶ X₁ ⊗ X₂) :
        (Over.map b).map (x + y) ≫ lift ((Over.map b).map (fst X₁ X₂) ≫ p₁)
          ((Over.map b).map (snd X₁ X₂) ≫ p₂) =
        (Over.map b).map x ≫ lift ((Over.map b).map (fst X₁ X₂) ≫ p₁)
          ((Over.map b).map (snd X₁ X₂) ≫ p₂) +
        (Over.map b).map y ≫ lift ((Over.map b).map (fst X₁ X₂) ≫ p₁)
          ((Over.map b).map (snd X₁ X₂) ≫ p₂) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [hfst, AddMonObj.add_comp, AddMonObj.add_comp, hfst, hfst]
        exact h_add₁ _ _
      · rw [hsnd, AddMonObj.add_comp, AddMonObj.add_comp, hsnd, hsnd]
        exact h_add₂ _ _
    exact (AddMonoidHom.mk' (fun x : U ⟶ X₁ ⊗ X₂ ↦ (Over.map b).map x ≫
      lift ((Over.map b).map (fst X₁ X₂) ≫ p₁) ((Over.map b).map (snd X₁ X₂) ≫ p₂))
      h_add).toIntLinearMap.isLinear

open Arakelov in
/-- **The iterated product of a base change of group objects is a base change of group
objects.** -/
theorem IsGroupBaseChange.iterProd {S S' : Scheme.{0}} {b : S' ⟶ S} {A : Over S} [AddObj A]
    {X : Over S'} [AddObj X] {p : (Over.map b).obj X ⟶ A} (h : IsGroupBaseChange (R := ℤ) b p)
    (n : ℕ) : ∃ q : (Over.map b).obj (Arakelov.iterProd X n) ⟶ Arakelov.iterProd A n,
      IsGroupBaseChange (R := ℤ) b q := by
  induction n with
  | zero => exact ⟨p, h⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨_, hq.tensor h⟩

end New

namespace ERH.BottomCMModelFamily

open New New.Arakelov

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : New.Parameters k} (M : BottomCMModelFamily P)

/-- **Node (S) from an additive isomorphism of iterated products of complex varieties.** Let
`X_s` and `X_0` be complex group schemes with models `A_s` (at `σ_s`) and `M.A Φ_vac` (at
`σ_bot`). An additive isomorphism `X_s^m ≅ X_0^{[P.E s : P.F] m}` of the iterated products over
`ℂ`, for some `m > 0`, gives `faltingsHeight A_s = [P.E s : P.F] · M.height Φ_vac`. -/
theorem faltingsHeight_eq_finrank_mul_of_complex_stableProductIso
    (s : ℕ) {L_s : Type} [Field L_s] [NumberField L_s] (σ_s : L_s →+* ℂ)
    (σ_bot : M.K P.vacuumBottomCMType →+* ℂ)
    {A_s : Over (Spec (of (𝓞 L_s)))} [IsAbelianScheme A_s] (hAs : HasHeight A_s)
    {X_s X_0 : Over (Spec (of ℂ))} [AddObj X_s] [AddObj X_0]
    {p_s : (Over.map (complexBase σ_s)).obj X_s ⟶ A_s}
    (hp_s : IsGroupBaseChange (R := ℤ) (complexBase σ_s) p_s)
    {p_0 : (Over.map (complexBase σ_bot)).obj X_0 ⟶ M.A P.vacuumBottomCMType}
    (hp_0 : IsGroupBaseChange (R := ℤ) (complexBase σ_bot) p_0)
    {m : ℕ} (hm : 0 < m)
    (e : iterProd X_s (m - 1) ≅ iterProd X_0 (Module.finrank P.F (P.E s) * m - 1))
    [IsAdditive e.hom] :
    faltingsHeight A_s = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType := by
  obtain ⟨q_s, hq_s⟩ := hp_s.iterProd (m - 1)
  obtain ⟨q_0, hq_0⟩ := hp_0.iterProd (Module.finrank P.F (P.E s) * m - 1)
  exact M.faltingsHeight_eq_finrank_mul_of_stableProduct_complexFibre s σ_s σ_bot hAs hm hq_s
    (hq_0.precomp_iso e)

end ERH.BottomCMModelFamily

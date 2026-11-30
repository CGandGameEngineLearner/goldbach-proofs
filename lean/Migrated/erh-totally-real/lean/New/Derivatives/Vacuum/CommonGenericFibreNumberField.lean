import Lib.Shimura.AbelianScheme.LinearModelCoefficients
import Lib.Shimura.AbelianScheme.CMTypeSpecialization
import Lib.Shimura.AbelianScheme.GenericOverlap
import Lib.CM.Colmez.FaltingsHeight
import New.Derivatives.Vacuum.VacuumDescent

/-!
# Two integral models of one complex variety have one generic fibre over a number field

Let `G` over `𝓞 K₁` and `B` over `𝓞 K₂` (`K₁, K₂ ⊆ ℂ` number fields) be abelian schemes with an
action of a ring `O`, whose complex fibres are both a given complex variety `X₀` (linear base
changes). An isomorphism of the two models need not exist over `K₁ K₂`, but:

`New.ModelDescent.exists_numberField_common_genericFibre`: there is a number field `T₀ ⊆ ℂ`
containing `K₁` and `K₂` such that for every number field `T ⊇ T₀` any base changes `G'`, `B'`
of `G`, `B` to `𝓞 T` have one generic fibre: a group `X` over `T` with linear base changes
`X → G'`, `X → B'` along `Spec T → Spec 𝓞 T`.

Proof. The comparison isomorphism of the two models is defined over every subring of `ℂ`
containing a finite set `s` of complex numbers (`exists_linear_comparison_coefficients`). Take
the finitely generated `ℚ`-algebra `R = (K₁ K₂)[s] ⊆ ℂ` and a specialisation `σ : R → T` to a
number field that fixes every algebraic element (`exists_specialization_fixing_algebraic_values`),
in particular `K₁` and `K₂`. The pull-back along `Spec T → Spec R` of the model over `R` is the
generic fibre of both `G'` and `B'`. The isomorphism over `T` is in general not the
specialisation of the given one over `ℂ`; none is claimed.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField New New.Arakelov

namespace New.ModelDescent

open ERH.VacuumDescent in
/-- **Two integral models of one complex variety have one generic fibre over a number field.** -/
theorem exists_numberField_common_genericFibre {O : Type} [Ring O]
    {K₁ K₂ : IntermediateField ℚ ℂ} [NumberField K₁] [NumberField K₂]
    (G : Over (Spec (.of (𝓞 K₁)))) (B : Over (Spec (.of (𝓞 K₂))))
    [IsAbelianScheme G] [ModuleObj O G] [IsAbelianScheme B] [ModuleObj O B]
    {X₀ : Over (Spec (.of ℂ))} [AddObj X₀] [ModuleObj O X₀]
    {p₁ : (Over.map (complexBase K₁.val.toRingHom)).obj X₀ ⟶ G}
    {p₂ : (Over.map (complexBase K₂.val.toRingHom)).obj X₀ ⟶ B}
    (hp₁ : IsGroupBaseChange (R := O) _ p₁) (hp₂ : IsGroupBaseChange (R := O) _ p₂) :
    ∃ (T₀ : IntermediateField ℚ ℂ) (_ : NumberField T₀) (h₁ : K₁ ≤ T₀) (h₂ : K₂ ≤ T₀),
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T] (h : T₀ ≤ T)
        (G' B' : Over (Spec (.of (𝓞 T)))) [AddObj G'] [ModuleObj O G'] [AddObj B']
        [ModuleObj O B']
        (π₁ : (Over.map (specMap (ringOfIntegersIncl (h₁.trans h)))).obj G' ⟶ G)
        (π₂ : (Over.map (specMap (ringOfIntegersIncl (h₂.trans h)))).obj B' ⟶ B),
        IsGroupBaseChange (R := O) _ π₁ → IsGroupBaseChange (R := O) _ π₂ →
        ∃ (X : Over (Spec (.of T))) (_ : AddObj X) (_ : ModuleObj O X)
          (p : (Over.map (genericBase T)).obj X ⟶ G') (q : (Over.map (genericBase T)).obj X ⟶ B'),
          IsGroupBaseChange (R := O) (genericBase T) p ∧
            IsGroupBaseChange (R := O) (genericBase T) q := by
  classical
  let a : 𝓞 K₁ →+* ℂ := K₁.val.toRingHom.comp (algebraMap (𝓞 K₁) K₁)
  let b : 𝓞 K₂ →+* ℂ := K₂.val.toRingHom.comp (algebraMap (𝓞 K₂) K₂)
  obtain ⟨s, hs⟩ := exists_linear_comparison_coefficients a b G B hp₁ hp₂
  -- the coefficient ring
  let K : IntermediateField ℚ ℂ := K₁ ⊔ K₂
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup K₁ K₂
  let R : Subalgebra ℚ ℂ := K.toSubalgebra ⊔ Algebra.adjoin ℚ (s : Set ℂ)
  have hKfg : K.toSubalgebra.FG :=
    Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.mp
      (show Module.Finite ℚ (Subalgebra.toSubmodule K.toSubalgebra) from ‹FiniteDimensional ℚ K›))
  have hRfg : R.FG := hKfg.sup (Subalgebra.fg_adjoin_finset s)
  have : Algebra.FiniteType ℚ R := (Subalgebra.fg_iff_finiteType R).mp hRfg
  obtain ⟨T₀, hT₀, σ₀, fixed⟩ :=
    ERH.CMReduction.exists_specialization_fixing_algebraic_values R.val
  have : NumberField T₀ := ⟨⟩
  have memK (x : ℂ) (hx : x ∈ K) : x ∈ R := (le_sup_left : K.toSubalgebra ≤ R) hx
  have fixK₀ (x : ℂ) (hx : x ∈ K) : (σ₀ ⟨x, memK x hx⟩ : ℂ) = x :=
    fixed ⟨x, memK x hx⟩ ((Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : K)).algebraMap (A := ℂ))
  have h₁ : K₁ ≤ T₀ := fun x hx ↦ by
    have h := fixK₀ x ((le_sup_left : K₁ ≤ K) hx)
    rw [← h]
    exact (σ₀ _).2
  have h₂ : K₂ ≤ T₀ := fun x hx ↦ by
    have h := fixK₀ x ((le_sup_right : K₂ ≤ K) hx)
    rw [← h]
    exact (σ₀ _).2
  refine ⟨T₀, inferInstance, h₁, h₂, ?_⟩
  intro T _ h G' B' _ _ _ _ π₁ π₂ hπ₁ hπ₂
  let σ : R →+* T := (IntermediateField.inclusion h).toRingHom.comp σ₀
  have fixK (x : ℂ) (hx : x ∈ K) : (σ ⟨x, memK x hx⟩ : ℂ) = x := fixK₀ x hx
  -- the two models over `R`
  let a' : 𝓞 K₁ →+* R := a.codRestrict R fun d ↦ memK _ ((le_sup_left : K₁ ≤ K) (d : K₁).2)
  let b' : 𝓞 K₂ →+* R := b.codRestrict R fun d ↦ memK _ ((le_sup_right : K₂ ≤ K) (d : K₂).2)
  have hmem : ∀ x ∈ s, x ∈ R.val.toRingHom.range := fun x hx ↦
    ⟨⟨x, (le_sup_right : Algebra.adjoin ℚ (s : Set ℂ) ≤ R) (Algebra.subset_adjoin hx)⟩, rfl⟩
  obtain ⟨e, he, -⟩ := hs R R.val.toRingHom a' b' Subtype.val_injective rfl rfl hmem
  let H := (Over.pullback (specMap a')).obj G
  let J := (Over.pullback (specMap b')).obj B
  let Xt := (Over.pullback (specMap σ)).obj H
  have cH := Variety.isGroupBaseChange_counit (O := O) (A := H) (specMap σ)
  have cG := Variety.isGroupBaseChange_counit (O := O) (A := G) (specMap a')
  have cJ := Variety.isGroupBaseChange_counit (O := O) (A := B) (specMap b')
  have cHJ := transport_linear_base_change cH e
  -- the base maps
  have ring₁ : σ.comp a' = (algebraMap (𝓞 T) T).comp (ringOfIntegersIncl (h₁.trans h)) := by
    ext d
    exact fixK _ ((le_sup_left : K₁ ≤ K) (d : K₁).2)
  have ring₂ : σ.comp b' = (algebraMap (𝓞 T) T).comp (ringOfIntegersIncl (h₂.trans h)) := by
    ext d
    exact fixK _ ((le_sup_right : K₂ ≤ K) (d : K₂).2)
  have eq₁ : specMap σ ≫ specMap a' = genericBase T ≫ specMap (ringOfIntegersIncl (h₁.trans h)) := by
    change Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom a') =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 T) T)) ≫
        Spec.map (CommRingCat.ofHom (ringOfIntegersIncl (h₁.trans h)))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ring₁]
  have eq₂ : specMap σ ≫ specMap b' = genericBase T ≫ specMap (ringOfIntegersIncl (h₂.trans h)) := by
    change Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (CommRingCat.ofHom b') =
      Spec.map (CommRingCat.ofHom (algebraMap (𝓞 T) T)) ≫
        Spec.map (CommRingCat.ofHom (ringOfIntegersIncl (h₂.trans h)))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      ring₂]
  obtain ⟨r₁, hr₁, -⟩ := compose_linear_base_changes eq₁ cH cG
  obtain ⟨r₂, hr₂, -⟩ := compose_linear_base_changes eq₂ cHJ cJ
  obtain ⟨u₁, hu₁, -⟩ := factor_linear_base_change (genericBase T)
    (specMap (ringOfIntegersIncl (h₁.trans h))) rfl hr₁
  obtain ⟨u₂, hu₂, -⟩ := factor_linear_base_change (genericBase T)
    (specMap (ringOfIntegersIncl (h₂.trans h))) rfl hr₂
  obtain ⟨e₁, he₁, -⟩ := exists_linearIso_over_model
    (Variety.isGroupBaseChange_counit (O := O) (A := G) (specMap (ringOfIntegersIncl (h₁.trans h)))) hπ₁
  obtain ⟨e₂, he₂, -⟩ := exists_linearIso_over_model
    (Variety.isGroupBaseChange_counit (O := O) (A := B) (specMap (ringOfIntegersIncl (h₂.trans h)))) hπ₂
  exact ⟨Xt, inferInstance, inferInstance, u₁ ≫ e₁.hom, u₂ ≫ e₂.hom,
    transport_linear_base_change hu₁ e₁, transport_linear_base_change hu₂ e₂⟩

end New.ModelDescent

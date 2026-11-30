import New.Derivatives.Vacuum.PhysicalCMMarkedProlongation
import Lib.Shimura.AbelianScheme.AlgebraicValuationGoodModel
import Lib.Shimura.WeakNeron.HomExtension.OrderAction
import Lib.ClassField.Places.InertiaFieldIntegral
import Lib.Shimura.WeakNeron.ProperModel
import Lib.Shimura.WeakNeron.NeutralGroup
import Lib.Shimura.WeakNeron.Specialization.Torsion

/-! # Integral neutral groups and their special torsion on the physical number-field model -/

noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory New New.Variety New.WeakNeron NumberField IsLocalRing
namespace ERH.CMReduction

/-- The neutral group of this weak Néron model inherits arbitrarily large torsion.
Properness of its special fibre gives the completed full-order model. -/
theorem neutral_special_torsion_of_unramified_division {K : IntermediateField ℚ ℂ} [NumberField K] {E : Type} [Field E] [NumberField E]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 E) X]
    {C : Over (Spec (.of ℂ))} [IsAbelianScheme C] [ModuleObj (𝓞 E) C]
    {π : (Over.map (specMap K.val.toRingHom)).obj C ⟶ X} (hp : IsGroupBaseChange (R := 𝓞 E) _ π)
    {ι : Type} [Finite ι] (L : LineBundle C.left ι) (emb : L.IsProjEmbedding C.hom)
    {V : Type} [FinComplexSpace V] (u : Uniformisation C V)
    {g : ℕ} (dim : SmoothOfRelativeDimension g X.hom) (rank : Module.finrank ℂ V = g)
    [Algebra K Ω] [IsAlgClosure K Ω] {v : FinPlace K} {A : ClosurePlace} (hv : IsPlaceOver A v)
    (unram : ∀ ℓ : ℕ, 0 < ℓ → A.valuation (ℓ : Ω) = 1 →
      ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
        ∀ σ : Gal(Ω/T), σ ∈ inertiaGroup Gal(Ω/T) A →
          ∀ n : ℕ, divisionGalois (O := 𝓞 E) X (ℓ ^ (n + 1)) (σ.restrictScalars K) = 1) :
    ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
      let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
      let V := A.comap F.val.toRingHom
      let Y := (Over.pullback (specMap (algebraMap K F))).obj X
      SH V F ∧
      ∃ (G : Model V Y) (_ : AddObj G.Y)
        (π : (Over.map (specMap (algebraMap V F))).obj Y ⟶ G.Y),
        π.left = G.j ∧ ModelDescent.AdditiveModelChange _ π ∧ GeometricallyConnected G.Y.hom ∧
        SmoothOfRelativeDimension g G.Y.hom ∧
        (IsProper ((Over.pullback (specMap (residue V))).obj G.Y).hom → ModelDescent.HasCompleteGoodModelAt X v) ∧
        ∃ B : ℕ, {m : ℕ | (m : ResidueField V) ≠ 0 ∧
          ∃ S : Finset (𝟙_ _ ⟶ (Over.pullback (specMap (residue V))).obj G.Y),
            (∀ x ∈ S, m • x = 0) ∧
            m ^ (2 * g) ≤ B * S.card}.Infinite := by
  obtain ⟨T,fin,hs,counts,_,n,M,irr,lifts⟩ :=
    marked_prolongation_of_unramified_division hp L emb u dim rank hv unram
  let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
  let V := A.comap F.val.toRingHom
  let f := specMap (algebraMap K F)
  let Y := (Over.pullback f).obj X
  have : IsDiscreteValuationRing V := hs.1
  have := hs.2.1
  have := hs.2.2.1
  have := hs.2.2.2
  have dimY : SmoothOfRelativeDimension g Y.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback (IsPullback.of_hasPullback X.hom f) dim
  obtain ⟨G,_,π,e,hπ,conn,c,hc,hl⟩ := exists_neutral_group_model V F hs Y n M irr lifts
  have dimG := Ord.model_smoothOfRelativeDimension dimY G
  have := G.sep
  refine ⟨T,fin,hs,G,inferInstance,π,e,hπ,conn,dimG,?_,special_torsion_of_lifting_multiples dimY dimG hπ c (by omega) hl counts⟩
  intro sp
  have : NumberField T := NumberField.of_module_finite K T
  have : IsGalois K Ω := {}
  obtain ⟨w,hw⟩ := exists_isPlaceOver_of_val_ne_one T (x := (v.q : Ω))
    (Nat.cast_ne_zero.mpr v.one_lt_q.ne_zero) hv.valuation_q_lt_one.ne
  let a := valuationRingInclusion A (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A))
  have localMap : IsLocalHom a := inferInstanceAs (IsLocalHom (valuationRingInclusion A
    (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A))))
  have ha : Function.Injective a := fun x y e ↦ Subtype.ext (Subtype.ext (congrArg (fun t : A => (t : Ω)) e))
  have := G.qc
  have := G.smooth
  have : IsIntegral Y.left := IsAbelianScheme.isIntegral_over_field Y
  have : IsIntegral G.Y.left := CubePerf.DvrExt.isIntegral_of_generic_fibre (HK := Y.left) (V := V) (K := F) (GI.isPullback_j G)
  let z := (0 : 𝟙_ _ ⟶ G.Y)
  have nz : G.Y.hom (z.left (closedPoint V)) = closedPoint V := by
    exact congrArg (fun u : Spec (.of V) ⟶ Spec (.of V) => u (closedPoint V)) (show z.left ≫ G.Y.hom = 𝟙 _ from Over.w z)
  have proper : IsProper G.Y.hom := @isProper_of_specialFibre V A _ _ _ _ _ _ a localMap ha hw.isIntegral_valuationRingInclusion _ _ G.Y.hom _ _ _ ⟨_,nz⟩ sp
  have : IsSchemeTheoreticallyDominant (specMap (algebraMap V F)) :=
    ModelDescent.isSchemeTheoreticallyDominant_specMap _ (IsFractionRing.injective V F)
  let _ : IsAbelianScheme G.Y := ModelDescent.abelian_of_proper_additive_model (G := Y) hπ
  obtain ⟨_,lin⟩ := exists_order_action_of_proper (O := 𝓞 E) hs hπ
  exact ModelDescent.hasCompleteGoodModelAt_of_intermediate_valuation X hv F G.Y lin

/-- At the selected prolongation of a specified marked number-field model, the neutral
smooth group has geometrically connected fibres and large prime-to-characteristic
special torsion. Properness of this special fibre supplies the required order-linear
completed model of the original group at this place. -/
theorem physicalCM_neutral_special_torsion {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (P : Parameters k) (s : ℕ) {K : IntermediateField ℚ ℂ} [NumberField K]
    {X : Over (Spec (.of K))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (hp : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    [Algebra K Ω] [IsAlgClosure K Ω] {v : FinPlace K} {A : ClosurePlace} (hv : IsPlaceOver A v) :
    ∃ T : IntermediateField K Ω, FiniteDimensional K T ∧
      let F := (IntermediateField.fixedField (inertiaGroup Gal(Ω/T) A)).restrictScalars K
      let V := A.comap F.val.toRingHom
      let Y := (Over.pullback (specMap (algebraMap K F))).obj X
      SH V F ∧
      ∃ (G : Model V Y) (_ : AddObj G.Y)
        (π : (Over.map (specMap (algebraMap V F))).obj Y ⟶ G.Y),
        π.left = G.j ∧ ModelDescent.AdditiveModelChange _ π ∧ GeometricallyConnected G.Y.hom ∧
        SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) G.Y.hom ∧
        (IsProper ((Over.pullback (specMap (residue V))).obj G.Y).hom → ModelDescent.HasCompleteGoodModelAt X v) ∧
        ∃ B : ℕ, {m : ℕ | (m : ResidueField V) ≠ 0 ∧
          ∃ S : Finset (𝟙_ _ ⟶ (Over.pullback (specMap (residue V))).obj G.Y),
            (∀ x ∈ S, m • x = 0) ∧
            m ^ (2 * Fintype.card (InfinitePlace (P.E s))) ≤ B * S.card}.Infinite := by
  have dim := ModelDescent.relativeDimension_of_complex_fibre X hp.isPullback (P.smoothOfRelativeDimension_cmVariety s)
  exact neutral_special_torsion_of_unramified_division hp (P.cmVarietyBundle s) (P.isProjEmbedding_cmVarietyBundle s)
    (P.cmVarietyUniformisation s) dim (by simp [Module.finrank_fintype_fun_eq_card]) hv
    (physicalDivision_potentially_unramified P s hp dim hv)

end ERH.CMReduction

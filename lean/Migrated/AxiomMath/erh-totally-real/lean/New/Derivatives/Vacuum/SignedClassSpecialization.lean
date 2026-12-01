import New.Derivatives.Vacuum.ThetaModelFrame
import New.Derivatives.Vacuum.ThetaPushforward
import New.Derivatives.Vacuum.SignedClassParameterEmbeddings
import Lib.Shimura.AbelianScheme.CubeDedekindUniqueness

/-! # Specialization of a semilinearly fixed Picard class on its marked group -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New
open scoped TensorProduct

namespace ERH.VacuumDescent
open ThetaPushforward

variable {K k : Type} [Field K] [Field k] [Algebra K k] [Countable k] [IsAlgClosed k] [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower K k ℂ]

/-- If the complex class of a finite-type family on the marked variety is
fixed by all complex field endomorphisms over the ground field, some
ground-field point of the family gives exactly this complex class. -/
theorem exists_specialization_of_fixed_class (X : Over (Spec (.of K))) [IsProper X.hom]
    [Flat X.hom] [GeometricallyIntegral X.hom] (D : Subalgebra k ℂ) (fg : D.FG)
    (d : Pic (schemeOver (S := D) X).left)
    (b : Pic (schemeOver (S := ℂ) X).left) (orig : Pic.pull (ModelDescent.bcMap X.hom (D.val.restrictScalars K)) d = b)
    (fixed : ∀ σ : ℂ →ₐ[k] ℂ, Pic.pull (ModelDescent.bcMap X.hom (σ.restrictScalars K)) b = b) :
    ∃ v : D →ₐ[k] k, b = Pic.pull (ModelDescent.bcMap X.hom (((Algebra.ofId k ℂ).comp v).restrictScalars K)) d := by
  have : Algebra.FiniteType k D := (Subalgebra.fg_iff_finiteType D).mp fg
  let R := ℂ ⊗[k] D
  let : IsDomain R := isDomain_parameter_baseChange
  let F := FractionRing R
  let Y := schemeOver (S := R) X
  let Z := schemeOver (S := F) Y
  let W := schemeOver (S := ℂ) X
  let i : ℂ →ₐ[k] R := Algebra.TensorProduct.includeLeft
  let j : D →ₐ[k] R := Algebra.TensorProduct.includeRight
  obtain ⟨f⟩ := exists_complex_embedding_parameter_fraction (k := k) (D := D)
  let u : R →ₐ[k] ℂ := f.comp (IsScalarTower.toAlgHom k R F)
  let σ := u.comp i
  let g := u.comp j
  have inj : Function.Injective j := by
    intro x y h
    let e := Algebra.TensorProduct.productMap (AlgHom.id k ℂ) D.val
    have retract (z : D) : e (j z) = z.val :=
      AlgHom.congr_fun (Algebra.TensorProduct.productMap_right (AlgHom.id k ℂ) D.val) z
    exact Subtype.val_injective ((retract x).symm.trans ((congrArg e h).trans (retract y)))
  obtain ⟨τ, hτ⟩ := exists_complex_endomorphism_between_parameters D.val g
    Subtype.val_injective (f.injective.comp ((IsFractionRing.injective R F).comp inj))
  have eqτ : (τ.restrictScalars K).comp (D.val.restrictScalars K) = g.restrictScalars K := AlgHom.ext hτ
  have right : Pic.pull (ModelDescent.bcMap X.hom (g.restrictScalars K)) d = b := by
    rw [← eqτ, ← ModelDescent.bcMap_comp, Pic.pull_comp, orig, fixed]
  let m := ModelDescent.bcMap X.hom (u.restrictScalars K)
  let n := W.hom ≫ specMap f.toRingHom
  have triangle : specMap f.toRingHom ≫ specMap (algebraMap R F) = specMap u.toRingHom :=
    ModelDescent.spMap_comp_eq (f := algebraMap R F) (g := f.toRingHom) rfl
  have comp : m ≫ Y.hom = n ≫ specMap (algebraMap R F) := by
    change ModelDescent.bcMap X.hom (u.restrictScalars K) ≫ pullback.snd _ _ = (W.hom ≫ _) ≫ _
    rw [ModelDescent.bcMap_snd, Category.assoc, triangle]
    rfl
  let h : W.left ⟶ Z.left := pullback.lift m n comp
  have fst : h ≫ projection Y = m := pullback.lift_fst ..
  have snd : h ≫ Z.hom = n := pullback.lift_snd ..
  have sq : IsPullback h W.hom Z.hom (specMap f.toRingHom) := by
    apply IsPullback.of_right (h₁₂ := projection Y) (v₁₃ := Y.hom) (h₂₂ := specMap (algebraMap R F))
      _ snd (.of_hasPullback _ _)
    rw [fst, triangle]
    exact ModelDescent.isPullback_bcMap X.hom (u.restrictScalars K)
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.snd X.hom _))
  have : IsProper Z.hom := inferInstanceAs (IsProper (pullback.snd Y.hom _))
  have : GeometricallyIntegral Y.hom := inferInstanceAs (GeometricallyIntegral (pullback.snd X.hom _))
  have : GeometricallyIntegral Z.hom := inferInstanceAs (GeometricallyIntegral (pullback.snd Y.hom _))
  apply exists_specialization_of_generic_class X b d
  apply Pic.eq_zero_of_pull_field_eq_zero f.toRingHom Z.hom sq
  rw [← Pic.pull_comp, fst, map_sub, ← Pic.pull_comp, ← Pic.pull_comp,
    ModelDescent.bcMap_comp, ModelDescent.bcMap_comp]
  exact sub_eq_zero.mpr ((fixed σ).trans right.symm)


section Arithmetic

open NumberField

/-- Specialization over the algebraic closure on the original number-field
variety. The homomorphism retains the original finite parameter algebra. -/
theorem exists_algebraic_specialization_of_fixed_class
    {K : IntermediateField ℚ ℂ} [NumberField K] (X : Over (Spec (.of K))) [IsProper X.hom]
    [Flat X.hom] [GeometricallyIntegral X.hom] (D₀ : Subalgebra K ℂ) (fg₀ : D₀.FG)
    (d : Pic (schemeOver (S := D₀) X).left) (b : Pic (schemeOver (S := ℂ) X).left)
    (orig : Pic.pull (ModelDescent.bcMap X.hom D₀.val) d = b)
    (fixed : ∀ σ : ℂ →ₐ[algebraicClosure K ℂ] ℂ, Pic.pull (ModelDescent.bcMap X.hom (σ.restrictScalars K)) b = b) :
    ∃ v : D₀ →ₐ[K] algebraicClosure K ℂ, b = Pic.pull
      (ModelDescent.bcMap X.hom ((algebraicClosure K ℂ).val.comp v)) d := by
  let A := algebraicClosure K ℂ
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have : Module.IsTorsionFree K A := Module.isTorsionFree_iff_algebraMap_injective.mpr (algebraMap K A).injective
  have : Countable A := Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max K A).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  obtain ⟨t, ht⟩ := fg₀
  let D := Algebra.adjoin A (t : Set ℂ)
  have hD : D.FG := ⟨t, rfl⟩
  have inc : D₀ ≤ D.restrictScalars K := by
    rw [← ht]
    exact Algebra.adjoin_le fun x hx ↦ Algebra.subset_adjoin hx
  let a : D₀ →ₐ[K] D := {
    toFun x := ⟨x.val, inc x.property⟩
    map_add' _ _ := rfl
    map_mul' _ _ := rfl
    map_one' := rfl
    map_zero' := rfl
    commutes' _ := Subtype.ext rfl }
  let d' := Pic.pull (ModelDescent.bcMap X.hom a) d
  have h : Pic.pull (ModelDescent.bcMap X.hom (D.val.restrictScalars K)) d' = b := by
    change Pic.pull _ (Pic.pull _ d) = b
    rw [← Pic.pull_comp, ModelDescent.bcMap_comp_of_eq X.hom a _ D₀.val (fun _ ↦ rfl), orig]
  obtain ⟨v, eq⟩ := exists_specialization_of_fixed_class X D hD d' b h fixed
  refine ⟨(v.restrictScalars K).comp a, eq.trans ?_⟩
  change Pic.pull _ (Pic.pull _ d) = _
  rw [← Pic.pull_comp, ModelDescent.bcMap_comp]
  rfl

/-- On the same number-field variety, a fixed finite-type Picard class
is defined over a finite extension. Only the images of the finitely many
parameters of its original presentation are adjoined. -/
theorem exists_numberField_of_fixed_class
    {K : IntermediateField ℚ ℂ} [NumberField K] (X : Over (Spec (.of K))) [IsProper X.hom]
    [Flat X.hom] [GeometricallyIntegral X.hom] (D : Subalgebra K ℂ) (fg : D.FG)
    (d : Pic (schemeOver (S := D) X).left) (b : Pic (schemeOver (S := ℂ) X).left)
    (orig : Pic.pull (ModelDescent.bcMap X.hom D.val) d = b)
    (fixed : ∀ σ : ℂ →ₐ[algebraicClosure K ℂ] ℂ, Pic.pull (ModelDescent.bcMap X.hom (σ.restrictScalars K)) b = b) :
    ∃ (T : IntermediateField ℚ ℂ) (_ : NumberField T) (h : K ≤ T),
      letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
      ∃ c : Pic (schemeOver (S := T) X).left,
        Pic.pull (ModelDescent.bcMap X.hom (⟨T.val.toRingHom, fun _ ↦ rfl⟩ : T →ₐ[K] ℂ)) c = b := by
  classical
  obtain ⟨v, eq⟩ := exists_algebraic_specialization_of_fixed_class X D fg d b orig fixed
  let w := (algebraicClosure K ℂ).val.comp v
  obtain ⟨s, hs⟩ := (Subalgebra.fg_iff_finiteType D).mp fg |>.out
  let points := s.image w
  let T := K ⊔ IntermediateField.adjoin ℚ (points : Set ℂ)
  have incl : K ≤ T := le_sup_left
  have nf : NumberField T := by
    apply numberField_sup_adjoin_finset
    intro z hz
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    exact (isIntegral_trans (R := ℚ) (A := K) _ (v a).property).isAlgebraic
  have mem (a : D) : w a ∈ T := by
    have h : a ∈ Algebra.adjoin K (s : Set D) := by rw [hs]; trivial
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      have sub : IntermediateField.adjoin ℚ (points : Set ℂ) ≤ T := le_sup_right
      exact sub (IntermediateField.subset_adjoin ℚ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    | algebraMap x => rw [w.commutes]; exact incl x.property
    | add a b _ _ ha hb => rw [map_add]; exact T.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact T.mul_mem ha hb
  let := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let t : D →ₐ[K] T := ⟨w.toRingHom.codRestrict T.toSubring mem, fun x ↦ Subtype.ext (w.commutes x)⟩
  let j : T →ₐ[K] ℂ := ⟨T.val.toRingHom, fun _ ↦ rfl⟩
  refine ⟨T, nf, incl, Pic.pull (ModelDescent.bcMap X.hom t) d, ?_⟩
  rw [← Pic.pull_comp, ModelDescent.bcMap_comp_of_eq X.hom t j w (fun _ ↦ rfl)]
  exact eq.symm

end Arithmetic

end ERH.VacuumDescent

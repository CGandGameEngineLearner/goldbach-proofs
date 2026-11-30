import Lib.CM.Colmez.FaltingsHeight
import Lib.CM.Colmez.ChartChange

/-!
# The derivative of the chart coordinates along a uniformising family, in two charts

Let `A` be a commutative group scheme over `Spec 𝓞 K`, `σ : K →+* ℂ`, and `e` an additive family
of points of `A` over the complex base, holomorphic at `0` (a uniformising family of the complex
fibre). The jet of `e` at `0` in a direction `w` is a tangent vector of `A` over `ℂ`, and its
coordinates in a chart `z` at the origin of the generic fibre are the derivatives
`d(z_i ∘ e)_0 (w)` (`exists_tangent_of_jet`). Hence, for two charts `z`, `z'`,
`d(z' ∘ e)_0 (w) = σ(G) · d(z ∘ e)_0 (w)`, where `G` is the matrix of the change of chart over
`K` (`fderiv_chart_eq_mulVec`): the chain rule, without an analytification.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {O : Type} [Ring O] [ModuleObj O A] {P : Type} [FinComplexSpace P]

/-- The complex base is the generic point followed by `σ`. -/
lemma specMap_comp_genericBase (σ : K →+* ℂ) :
    Spec.map (ofHom σ) ≫ genericBase K = complexBase σ := by
  rw [genericBase, complexBase, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- **The jet of a uniformising family is a tangent vector with the derivatives as
coordinates.** The tangent vector `y` is the jet of the family at `0` in the direction `w`
(`New.IsJet`), it vanishes modulo `ε`, and its coordinates in every chart are the derivatives
`d(z_i ∘ e)_0 (w)`. -/
lemma exists_tangent_of_jet (σ : K →+* ℂ) (e : P →+ (Over.mk (complexBase σ) ⟶ A))
    (he : HolomorphicAt (fun v ↦ (e v).left) 0) (w : P) :
    ∃ (t : Spec (of (TrivSqZeroExt ℂ ℂ)) ⟶ Spec (of (𝓞 K)))
      (_ : Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ)) ≫ genericBase K = t) (y : Over.mk t ⟶ A),
      IsJet (fun v ↦ (e v).left) 0 (LinearMap.applyₗ w) y.left ∧
      IsInfinitesimal (dualFst ℂ) y ∧
      ∀ {ι : Type} [Fintype ι] {V : A.left.Opens} (z : ι → Γ(A.left, V))
        {m : O → Matrix ι ι (of K)}, IsLieChart A (genericBase K) V z m → ∀ i : ι,
        (tangentCoords z y i).snd =
          fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w := by
  obtain ⟨τ, hτ⟩ := he.exists_isJet (M := ℂ) (LinearMap.applyₗ w)
  have h_base : τ ≫ A.hom = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ complexBase σ :=
    hτ.comp_base_eq (s := A.hom) (b := complexBase σ) fun v ↦ Over.w (e v)
  have ht : Spec.map (ofHom σ ≫ ofHom (inlHom ℂ ℂ)) ≫ genericBase K =
      specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ complexBase σ := by
    rw [Spec.map_comp, Category.assoc, specMap_comp_genericBase]
  -- the origin over `ℂ[ε]` is the base change of the origin over `ℂ`
  have h_zero : (0 : Over.mk (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ complexBase σ) ⟶ A) =
      (Over.homMk (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) :
        Over.mk (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ complexBase σ) ⟶
          Over.mk (complexBase σ)) ≫ (0 : Over.mk (complexBase σ) ⟶ A) :=
    (comp_zero _).symm
  refine ⟨_, ht, Over.homMk τ h_base, hτ, ?_, ?_⟩
  · -- the reduction of the jet is `e 0 = 0`
    have h_fst : Spec.map (dualFst ℂ) ≫ τ = (e 0).left := hτ.fst_comp
    rw [map_zero] at h_fst
    apply Over.OverMorphism.ext
    have h_red : specMap (fstHom ℂ ℂ ℂ).toRingHom ≫ specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) =
        𝟙 (Spec (of ℂ)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ by simp))).trans
        (Spec.map_id _)
    simpa [Hom.zero_def, ← Category.assoc, h_red] using h_fst
  · intro ι _ V z m hz i
    have h_zero_in : LandsIn (0 : Over.mk (complexBase σ) ⟶ A).left V :=
      hz.zero_landsIn (specMap_comp_genericBase σ)
    have h_e0 : (e 0).left = (0 : Over.mk (complexBase σ) ⟶ A).left := by rw [map_zero]
    have h_val := hτ.ofSection_eq (U := V) (by rw [h_e0]; exact h_zero_in) (z i)
    have h_zero_val : PointFn.ofSection (z i) (of (TrivSqZeroExt ℂ ℂ))
        (0 : Over.mk (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ complexBase σ) ⟶ A).left =
        algebraMap ℂ (TrivSqZeroExt ℂ ℂ)
          (PointFn.ofSection (z i) (of ℂ) (0 : Over.mk (complexBase σ) ⟶ A).left) := by
      have h_left : (0 : Over.mk (specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ complexBase σ) ⟶
          A).left = Spec.map (ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) ≫
            (0 : Over.mk (complexBase σ) ⟶ A).left :=
        congrArg CommaMorphism.left h_zero
      rw [h_left]
      exact PointFn.isRegularOn_ofSection (z i) _ _ h_zero_in
    simp only [tangentCoords, Over.homMk_left, h_val, h_zero_val, snd_sub, snd_add, snd_inl,
      snd_inr, zero_add, algebraMap_eq_inl, sub_zero, LinearMap.applyₗ_apply_apply,
      ContinuousLinearMap.coe_coe]

/-- **The chain rule between two charts.** For charts `z`, `z'` at the origin of the generic
fibre and a family `e` of points over the complex base, additive and holomorphic at `0`, the
derivatives at `0` of the coordinates `z'` along `e` are the image under `σ` of the matrix of
the change of chart over `K`, applied to the derivatives of the coordinates `z`. -/
theorem fderiv_chart_eq_mulVec {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    {V V' : A.left.Opens} {z : ι → Γ(A.left, V)} {z' : ι' → Γ(A.left, V')}
    {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart A (genericBase K) V' z' m')
    (σ : K →+* ℂ) (e : P →+ (Over.mk (complexBase σ) ⟶ A))
    (he : HolomorphicAt (fun v ↦ (e v).left) 0) (w : P) :
    (fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (e v).left) 0 w) =
      ((LinearMap.toMatrix' (chartChangeEquiv z' hz hz' (genDualBase_eq K) :
        (ι → K) →ₗ[K] (ι' → K))).map σ).mulVec
        (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w) := by
  obtain ⟨t, ht, y, -, hy, h_coords⟩ := exists_tangent_of_jet (O := O) σ e he w
  have h_y : y = tangentOf hz ht (fun i ↦ (tangentCoords z y i).snd) := eq_tangentOf hz ht hy
  have h_change := chartChange_eq_mulVec z' hz hz' ht (fun i ↦ (tangentCoords z y i).snd)
  have h_cc : chartChange z' hz ht (fun i ↦ (tangentCoords z y i).snd) =
      fun j ↦ (tangentCoords z' y j).snd := by
    funext j
    simp only [chartChange]
    rw [← h_y]
  have h1 : (fun j ↦ (tangentCoords z' y j).snd) =
      fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (e v).left) 0 w :=
    funext fun j ↦ h_coords z' hz' j
  have h2 : (fun i ↦ (tangentCoords z y i).snd) =
      fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w :=
    funext fun i ↦ h_coords z hz i
  rw [h_cc, h1, h2] at h_change
  simpa using h_change

end New.Arakelov

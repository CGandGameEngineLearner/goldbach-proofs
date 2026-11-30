import Lib.CM.Colmez.TangentMap
import Lib.CM.Colmez.PeriodChartChange

/-!
# The tangent map of a homomorphism over `ℂ`, and the chain rule along it

For an additive morphism `f : A ⟶ B` of commutative group schemes over `Spec 𝓞 K` with charts `z`,
`z'` at the origins of the generic fibres:

* `tangentMap_eq_mulVec`: over any `K`-algebra `C` the tangent map of `f` is given by the image in
  `C` of its matrix over `K` (as erh-14's `chartChange_eq_mulVec`);
* `compHom`: composition with `f` on points, as an additive map;
* `fderiv_chart_comp_hom_eq_mulVec`: **the chain rule** — for a family `e` of points of `A` over
  the complex base, additive and holomorphic at `0`,
  `d(z' ∘ f ∘ e)_0 (w) = σ(M_f) · d(z ∘ e)_0 (w)`. The jet of `e` along `w` is a tangent vector
  `y` of `A` over `ℂ`; `y ≫ f` is the jet of `f ∘ e` (uniqueness of jets), and its coordinates are
  the tangent map of the coordinates of `y`.

This is the second step of the isogeny formula for the Faltings height.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
  {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}
  {C : Type} [CommRing C] {φ : of K ⟶ of C}
  {t : Spec (of (TrivSqZeroExt C C)) ⟶ Spec (of (𝓞 K))} (f : A ⟶ B) [IsAdditive f]

/-- **The matrix of the tangent map.** Over any `K`-algebra `C` (`φ : K → C`) the tangent map of
`f` is given by the image under `φ` of its matrix over `K`. -/
theorem tangentMap_eq_mulVec [DecidableEq ι] (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    tangentMap f z' hz ht c =
      ((LinearMap.toMatrix' (tangentMapₗ f z' hz hz' (genDualBase_eq K))).map φ.hom).mulVec c := by
  have ht' : Spec.map ((𝟙 (of K) ≫ ofHom φ.hom) ≫ ofHom (inlHom C C)) ≫ genericBase K = t := by
    rw [Category.id_comp]
    exact ht
  have h_basis (i : ι) : tangentMap f z' hz ht (φ.hom ∘ (Pi.single i (1 : K))) =
      φ.hom ∘ tangentMap f z' hz (genDualBase_eq K) (Pi.single i 1) :=
    tangentMap_baseChange f φ.hom hz hz' (genDualBase_eq K) ht' (Pi.single i 1)
  have h_c : c = ∑ i, c i • (φ.hom ∘ (Pi.single i (1 : K)) : ι → C) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h_lin : tangentMap f z' hz ht c =
      ∑ i, c i • tangentMap f z' hz ht (φ.hom ∘ (Pi.single i (1 : K))) := by
    conv_lhs => rw [h_c]
    exact (map_sum (tangentMapₗ f z' hz hz' ht) _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ (tangentMapₗ f z' hz hz' ht).map_smul _ _)
  rw [h_lin]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, h_basis, Function.comp_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.map_apply, LinearMap.toMatrix'_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

omit [NumberField K] in
/-- Composition with an additive morphism, on points, as an additive map. -/
def compHom {T : Over (Spec (of (𝓞 K)))} : (T ⟶ A) →+ (T ⟶ B) where
  toFun y := y ≫ f
  map_zero' := AddMonObj.zero_comp _
  map_add' _ _ := AddMonObj.add_comp _ _ _

omit [NumberField K] in
@[simp]
lemma compHom_apply {T : Over (Spec (of (𝓞 K)))} (y : T ⟶ A) : compHom f y = y ≫ f := rfl

variable {P : Type} [FinComplexSpace P]

/-- **The chain rule along a homomorphism.** For a family `e` of points of `A` over the complex
base, additive and holomorphic at `0`, the derivatives at `0` of the coordinates `z'` of `B` along
`f ∘ e` are the image under `σ` of the matrix of the tangent map of `f`, applied to the
derivatives of the coordinates `z` of `A` along `e`. -/
theorem fderiv_chart_comp_hom_eq_mulVec [DecidableEq ι]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (σ : K →+* ℂ) (e : P →+ (Over.mk (complexBase σ) ⟶ A))
    (he : HolomorphicAt (fun v ↦ (e v).left) 0) (w : P) :
    (fun j ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z' j) (of ℂ) (e v ≫ f).left) 0 w) =
      ((LinearMap.toMatrix' (tangentMapₗ f z' hz hz' (genDualBase_eq K))).map σ).mulVec
        (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w) := by
  let e' : P →+ (Over.mk (complexBase σ) ⟶ B) := (compHom f).comp e
  have he' : HolomorphicAt (fun v ↦ (e' v).left) 0 := he.comp_hom f.left
  obtain ⟨t, ht, y, h_jet, hy, h_coords⟩ := exists_tangent_of_jet (O := O) σ e he w
  obtain ⟨t', ht', y', h_jet', -, h_coords'⟩ := exists_tangent_of_jet (O := O) σ e' he' w
  obtain rfl : t = t' := ht.symm.trans ht'
  have h_eq : y' = y ≫ f :=
    Over.OverMorphism.ext (h_jet'.unique (h_jet.comp_hom f.left))
  funext j
  have h1 := h_coords' z' hz' j
  rw [h_eq, snd_tangentCoords_comp_hom f hz ht hy j, tangentMap_eq_mulVec f hz hz' ht] at h1
  rw [show (fun i ↦ fderiv ℂ (fun v ↦ PointFn.ofSection (z i) (of ℂ) (e v).left) 0 w) =
    fun i ↦ (tangentCoords z y i).snd from funext fun i ↦ (h_coords z hz i).symm]
  exact h1.symm

end New.Arakelov

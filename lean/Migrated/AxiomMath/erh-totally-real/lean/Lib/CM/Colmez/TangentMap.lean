import Lib.CM.Colmez.ChartChange

/-!
# The tangent map of a homomorphism of group schemes, in two charts

Let `f : A ⟶ B` be an additive morphism of commutative group schemes over `Spec 𝓞 K`, with charts
`z` of `A` and `z'` of `B` at the origins of the generic fibres. For a `K`-algebra `C`, a tangent
vector `y` of `A` over `C` (a `C[ε]`-point vanishing modulo `ε`) is sent to the tangent vector
`y ≫ f` of `B`; in coordinates this is a `C`-linear map `tangentMap f : (ι → C) →ₗ[C] (ι' → C)`
(the same construction as erh-14's `chartChange`, with `≫ f` inserted), compatible with base
change, and it sends the Lie lattice of `A` into the Lie lattice of `B`
(`map_tangentMap_lieLattice_le`). This is the first step of the isogeny formula for the Faltings
height.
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

omit [NumberField K] [Fintype ι] [Fintype ι'] in
/-- The image of a tangent vector under an additive morphism is a tangent vector. -/
lemma isInfinitesimal_comp_hom {y : Over.mk t ⟶ A} (hy : IsInfinitesimal (dualFst C) y) :
    IsInfinitesimal (dualFst C) (y ≫ f) := by
  unfold IsInfinitesimal at hy ⊢
  rw [← Category.assoc, hy, AddMonObj.zero_comp]

/-- The tangent map of `f` in the charts `z`, `z'`, on tangent vectors over `C`. -/
def tangentMap (z' : ι' → Γ(B.left, V')) (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) : ι' → C :=
  fun j ↦ (tangentCoords z' (tangentOf hz ht c ≫ f) j).snd

/-- The image under `f` of the tangent vector with coordinates `c` is the tangent vector with
coordinates `tangentMap f c`. -/
lemma tangentOf_tangentMap (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    tangentOf hz' ht (tangentMap f z' hz ht c) = tangentOf hz ht c ≫ f :=
  (eq_tangentOf hz' ht (isInfinitesimal_comp_hom f (isInfinitesimal_tangentOf hz ht c))).symm

omit [ModuleObj O B] [Fintype ι'] [IsAdditive f] in
/-- The coordinates of the image of a tangent vector. -/
lemma snd_tangentCoords_comp_hom (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) {y : Over.mk t ⟶ A}
    (hy : IsInfinitesimal (dualFst C) y) (j : ι') :
    (tangentCoords z' (y ≫ f) j).snd =
      tangentMap f z' hz ht (fun i ↦ (tangentCoords z y i).snd) j := by
  simp only [tangentMap]
  rw [← eq_tangentOf hz ht hy]

lemma tangentMap_add (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c c' : ι → C) :
    tangentMap f z' hz ht (c + c') = tangentMap f z' hz ht c + tangentMap f z' hz ht c' := by
  funext j
  simp only [tangentMap, Pi.add_apply]
  rw [tangentOf_add, AddMonObj.add_comp,
    hz'.tangentCoords_add ht (isInfinitesimal_comp_hom f (isInfinitesimal_tangentOf hz ht c))
      (isInfinitesimal_comp_hom f (isInfinitesimal_tangentOf hz ht c')), Pi.add_apply, snd_add]

lemma tangentMap_smul (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (a : C) (c : ι → C) :
    tangentMap f z' hz ht (a • c) = a • tangentMap f z' hz ht c := by
  funext j
  have h := IsEtaleChart.tangentCoords_comp (z := z') (hz'.zero_landsIn ht)
    (isInfinitesimal_comp_hom f (isInfinitesimal_tangentOf hz ht c)) (dualScale ht a) rfl
  simp only [tangentMap, Pi.smul_apply]
  rw [tangentOf_smul, Category.assoc, h]
  simp [epsScale]

/-- **The tangent map of an additive morphism is `C`-linear in the chart coordinates.** -/
def tangentMapₗ (z' : ι' → Γ(B.left, V')) (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) : (ι → C) →ₗ[C] (ι' → C) where
  toFun := tangentMap f z' hz ht
  map_add' := tangentMap_add f hz hz' ht
  map_smul' := tangentMap_smul f hz hz' ht

/-- **The tangent map commutes with base change.** -/
lemma tangentMap_baseChange {C' : Type} [CommRing C'] (χ : C →+* C')
    {t' : Spec (of (TrivSqZeroExt C' C')) ⟶ Spec (of (𝓞 K))}
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t)
    (ht' : Spec.map ((φ ≫ ofHom χ) ≫ ofHom (inlHom C' C')) ≫ genericBase K = t') (c : ι → C) :
    tangentMap f z' hz ht' (χ ∘ c) = χ ∘ tangentMap f z' hz ht c := by
  funext j
  have h := IsEtaleChart.tangentCoords_comp (z := z') (hz'.zero_landsIn ht)
    (isInfinitesimal_comp_hom f (isInfinitesimal_tangentOf hz ht c)) (dualBaseChange χ ht ht') rfl
  simp only [tangentMap, Function.comp_apply]
  rw [tangentOf_baseChange χ hz ht ht', Category.assoc, h]
  simp [snd_dualMap]

/-! ### The Lie lattices -/

/-- The image of an integral tangent vector under an additive morphism is an integral tangent
vector. -/
lemma IsIntegralTangent.comp_hom {y : Over.mk (intDualBase K) ⟶ A}
    (hy : IsIntegralTangent A y) : IsIntegralTangent B (y ≫ f) := by
  unfold IsIntegralTangent IsInfinitesimal at hy ⊢
  rw [← Category.assoc, hy, AddMonObj.zero_comp]

omit [ModuleObj O B] [Fintype ι'] [IsAdditive f] in
/-- **The coordinates of the image of an integral tangent vector** are the tangent map of `f`
over `K` applied to its coordinates. -/
lemma lieCoords_comp_hom (hz : IsLieChart A (genericBase K) V z m)
    {y : Over.mk (intDualBase K) ⟶ A} (hy : IsIntegralTangent A y) :
    lieCoords B z' (y ≫ f) = tangentMap f z' hz (genDualBase_eq K) (lieCoords A z y) := by
  funext j
  exact snd_tangentCoords_comp_hom f hz (genDualBase_eq K) hy.isInfinitesimal_genericTangent j

/-- **The tangent map sends the Lie lattice of `A` into the Lie lattice of `B`.** -/
theorem map_tangentMap_lieLattice_le (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m') :
    (lieLattice A z).map ((tangentMapₗ f z' hz hz' (genDualBase_eq K)).restrictScalars (𝓞 K)) ≤
      lieLattice B z' := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨y, hy, rfl⟩ := (mem_lieLattice_iff A z hz).1 hc
  exact Submodule.subset_span ⟨y ≫ f, hy.comp_hom f, lieCoords_comp_hom f hz hy⟩

end New.Arakelov

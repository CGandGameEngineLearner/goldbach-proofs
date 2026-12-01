import Lib.CM.Colmez.GenericFibreTangent

/-!
# Homomorphisms from the generic fibre of one group scheme to another: the tangent map

`GenericFibreTangent.lean` treats two group schemes `A`, `B` over `Spec 𝓞 K` with a common
generic fibre `X` (`p : X ⟶ A`, `q : X ⟶ B` both base changes). Its statements about the map from
`A` to `B` use of `q` only that it is additive on points. Here `q` is any morphism from the
generic fibre `X` of `A` to `B` that is additive on points (`IsAdditivePush`) — for instance a
homomorphism of the generic fibres of `A` and `B` followed by the inclusion of the generic fibre
of `B`. The declarations are those of `GenericFibreTangent.lean`, with the same proofs, in the
namespace `New.Arakelov.GenHom`; the inverse correspondence has no analogue.

* `GenHom.genPush hp hq hw`: the additive map from the points of `A` to the points of `B` over a
  scheme over the generic point;
* `GenHom.genTangentMapₗ`: its tangent map in two charts, linear, compatible with base change,
  given by one matrix over `K` (`GenHom.genTangentMap_eq_mulVec`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

/-- A morphism `q` from an object over `Spec K`, pushed to `Spec 𝓞 K`, to a group object `B` over
`Spec 𝓞 K` is **additive on points**. -/
def IsAdditivePush {K : Type} [Field K] [NumberField K] {B : Over (Spec (of (𝓞 K)))} [AddObj B]
    {X : Over (Spec (of K))} [AddObj X] (q : (Over.map (genericBase K)).obj X ⟶ B) : Prop :=
  ∀ {T : Scheme.{0}} {u : T ⟶ Spec (of K)} {w : T ⟶ Spec (of (𝓞 K))}
    (hw : u ≫ genericBase K = w) (y₁ y₂ : Over.mk u ⟶ X),
    pushPoint q hw (y₁ + y₂) = pushPoint q hw y₁ + pushPoint q hw y₂

namespace GenHom

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {X : Over (Spec (of K))} [AddObj X] {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  [ModuleObj O X] {p : (Over.map (genericBase K)).obj X ⟶ A}
  {q : (Over.map (genericBase K)).obj X ⟶ B}
  (hp : IsGroupBaseChange (R := O) (genericBase K) p)
  (hq : IsAdditivePush q)

/-- **The map on points induced by `q`.** For a scheme `T` over the generic point of `Spec 𝓞 K`,
the additive map from the `T`-points of `A` to the `T`-points of `B`: a point of `A` is the image
of exactly one point of `X`, and this goes to its image under `q`. -/
def genPush {T : Scheme.{0}} {u : T ⟶ Spec (of K)} {w : T ⟶ Spec (of (𝓞 K))}
    (hw : u ≫ genericBase K = w) : (Over.mk w ⟶ A) →+ (Over.mk w ⟶ B) :=
  (AddMonoidHom.mk' (pushPoint q hw) (hq hw)).comp (hp.pushAddEquiv hw).symm.toAddMonoidHom

omit [ModuleObj O B] in
/-- The image in `A` of a point of `X` corresponds to its image in `B`. -/
lemma genPush_pushPoint {T : Scheme.{0}} {u : T ⟶ Spec (of K)} {w : T ⟶ Spec (of (𝓞 K))}
    (hw : u ≫ genericBase K = w) (y' : Over.mk u ⟶ X) :
    genPush hp hq hw (pushPoint p hw y') = pushPoint q hw y' := by
  change pushPoint q hw ((hp.pushAddEquiv hw).symm (hp.pushAddEquiv hw y')) = _
  rw [AddEquiv.symm_apply_apply]


omit [ModuleObj O B] in
/-- **The map is natural in the scheme of values.** -/
lemma genPush_precomp {T T' : Scheme.{0}} {u : T ⟶ Spec (of K)} {w : T ⟶ Spec (of (𝓞 K))}
    (hw : u ≫ genericBase K = w) {u' : T' ⟶ Spec (of K)} {w' : T' ⟶ Spec (of (𝓞 K))}
    (hw' : u' ≫ genericBase K = w') (a : Over.mk w' ⟶ Over.mk w) (hu : a.left ≫ u = u')
    (y : Over.mk w ⟶ A) : genPush hp hq hw' (a ≫ y) = a ≫ genPush hp hq hw y := by
  obtain ⟨y', rfl⟩ := exists_pushPoint_eq hp hw y
  let a' : Over.mk u' ⟶ Over.mk u := Over.homMk a.left hu
  have h1 : a ≫ pushPoint p hw y' = pushPoint p hw' (a' ≫ y') := by
    ext
    simp [pushPoint, a']
  have h2 : a ≫ pushPoint q hw y' = pushPoint q hw' (a' ≫ y') := by
    ext
    simp [pushPoint, a']
  rw [h1, genPush_pushPoint, genPush_pushPoint, h2]


omit [ModuleObj O B] in
/-- **The map preserves the points that vanish modulo a square-zero ideal.** -/
lemma isInfinitesimal_genPush {C C' : CommRingCat} (ψ : C ⟶ C') {u : Spec C ⟶ Spec (of K)}
    {w : Spec C ⟶ Spec (of (𝓞 K))} (hw : u ≫ genericBase K = w) {y : Over.mk w ⟶ A}
    (hy : IsInfinitesimal ψ y) : IsInfinitesimal ψ (genPush hp hq hw y) := by
  obtain ⟨y', rfl⟩ := exists_pushPoint_eq hp hw y
  rw [genPush_pushPoint]
  have hy' : IsInfinitesimal ψ y' := (hp.isInfinitesimal_push_iff ψ hw y').mp hy
  have hw' : (Spec.map ψ ≫ u) ≫ genericBase K = Spec.map ψ ≫ w := by rw [Category.assoc, hw]
  have key : (Over.homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ w) ⟶ Over.mk w) ≫
      pushPoint q hw y' = pushPoint q hw'
        ((Over.homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ u) ⟶ Over.mk u) ≫ y') := by
    ext
    simp [pushPoint]
  have h0 : pushPoint q hw' (0 : Over.mk (Spec.map ψ ≫ u) ⟶ X) = 0 := by
    have h := hq hw' (0 : Over.mk (Spec.map ψ ≫ u) ⟶ X) 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  unfold IsInfinitesimal at hy' ⊢
  rw [key, hy', h0]

/-! ### The tangent map in two charts -/

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
  {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}
  {C : Type} [CommRing C] {φ : of K ⟶ of C}
  {t : Spec (of (TrivSqZeroExt C C)) ⟶ Spec (of (𝓞 K))}

/-- The tangent map of the map in the charts `z`, `z'`, on tangent vectors over `C`:
the coordinates in `z'` of the tangent vector of `B` that corresponds to the tangent vector of
`A` with coordinates `c` in `z`. -/
def genTangentMap (z' : ι' → Γ(B.left, V')) (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) : ι' → C :=
  fun j ↦ (tangentCoords z' (genPush hp hq ht (tangentOf hz ht c)) j).snd

/-- The tangent vector of `B` corresponding to the tangent vector of `A` with coordinates `c` is
the one with coordinates `genTangentMap c`. -/
lemma tangentOf_genTangentMap (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    tangentOf hz' ht (genTangentMap hp hq z' hz ht c) = genPush hp hq ht (tangentOf hz ht c) :=
  (eq_tangentOf hz' ht
    (isInfinitesimal_genPush hp hq _ ht (isInfinitesimal_tangentOf hz ht c))).symm

omit [Fintype ι'] [ModuleObj O B] in
/-- The coordinates of the tangent vector corresponding to a tangent vector `y` of `A`. -/
lemma snd_tangentCoords_genPush (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) {y : Over.mk t ⟶ A}
    (hy : IsInfinitesimal (dualFst C) y) (j : ι') :
    (tangentCoords z' (genPush hp hq ht y) j).snd =
      genTangentMap hp hq z' hz ht (fun i ↦ (tangentCoords z y i).snd) j := by
  simp only [genTangentMap]
  rw [← eq_tangentOf hz ht hy]

lemma genTangentMap_add (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c c' : ι → C) :
    genTangentMap hp hq z' hz ht (c + c') =
      genTangentMap hp hq z' hz ht c + genTangentMap hp hq z' hz ht c' := by
  funext j
  simp only [genTangentMap, Pi.add_apply]
  rw [tangentOf_add, map_add,
    hz'.tangentCoords_add ht
      (isInfinitesimal_genPush hp hq _ ht (isInfinitesimal_tangentOf hz ht c))
      (isInfinitesimal_genPush hp hq _ ht (isInfinitesimal_tangentOf hz ht c')),
    Pi.add_apply, snd_add]

lemma genTangentMap_smul (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (a : C) (c : ι → C) :
    genTangentMap hp hq z' hz ht (a • c) = a • genTangentMap hp hq z' hz ht c := by
  funext j
  have hu : (dualScale ht a).left ≫ Spec.map (φ ≫ ofHom (inlHom C C)) =
      Spec.map (φ ≫ ofHom (inlHom C C)) := by
    change Spec.map (ofHom (epsScale C a)) ≫ Spec.map (φ ≫ ofHom (inlHom C C)) = _
    rw [← Spec.map_comp, Category.assoc, ← CommRingCat.ofHom_comp, epsScale_comp_inlHom]
  have h := IsEtaleChart.tangentCoords_comp (z := z') (hz'.zero_landsIn ht)
    (isInfinitesimal_genPush hp hq _ ht (isInfinitesimal_tangentOf hz ht c)) (dualScale ht a) rfl
  simp only [genTangentMap, Pi.smul_apply]
  rw [tangentOf_smul, genPush_precomp hp hq ht ht (dualScale ht a) hu, h]
  simp [epsScale]

/-- The tangent map of the map, as a `C`-linear map of the coordinate spaces. -/
def genTangentMapₗ (z' : ι' → Γ(B.left, V')) (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) : (ι → C) →ₗ[C] (ι' → C) where
  toFun := genTangentMap hp hq z' hz ht
  map_add' := genTangentMap_add hp hq hz hz' ht
  map_smul' := genTangentMap_smul hp hq hz hz' ht


/-- **The tangent map commutes with base change.** -/
lemma genTangentMap_baseChange {C' : Type} [CommRing C'] (χ : C →+* C')
    {t' : Spec (of (TrivSqZeroExt C' C')) ⟶ Spec (of (𝓞 K))}
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t)
    (ht' : Spec.map ((φ ≫ ofHom χ) ≫ ofHom (inlHom C' C')) ≫ genericBase K = t') (c : ι → C) :
    genTangentMap hp hq z' hz ht' (χ ∘ c) = χ ∘ genTangentMap hp hq z' hz ht c := by
  funext j
  have hu : (dualBaseChange χ ht ht').left ≫ Spec.map (φ ≫ ofHom (inlHom C C)) =
      Spec.map ((φ ≫ ofHom χ) ≫ ofHom (inlHom C' C')) := by
    change Spec.map (ofHom (dualMap χ)) ≫ Spec.map (φ ≫ ofHom (inlHom C C)) = _
    rw [← Spec.map_comp, Category.assoc, ← CommRingCat.ofHom_comp, dualMap_comp_inlHom,
      CommRingCat.ofHom_comp, Category.assoc]
  have h := IsEtaleChart.tangentCoords_comp (z := z') (hz'.zero_landsIn ht)
    (isInfinitesimal_genPush hp hq _ ht (isInfinitesimal_tangentOf hz ht c))
    (dualBaseChange χ ht ht') rfl
  simp only [genTangentMap, Function.comp_apply]
  rw [tangentOf_baseChange χ hz ht ht', genPush_precomp hp hq ht ht' (dualBaseChange χ ht ht') hu,
    h]
  simp [snd_dualMap]

/-- **The matrix of the tangent map.** Over any `K`-algebra `C` (`φ : K → C`) the tangent map of
the map is given by the image under `φ` of its matrix over `K`. -/
theorem genTangentMap_eq_mulVec [DecidableEq ι] (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    genTangentMap hp hq z' hz ht c =
      ((LinearMap.toMatrix' (genTangentMapₗ hp hq z' hz hz' (genDualBase_eq K))).map
        φ.hom).mulVec c := by
  have ht' : Spec.map ((𝟙 (of K) ≫ ofHom φ.hom) ≫ ofHom (inlHom C C)) ≫ genericBase K = t := by
    rw [Category.id_comp]
    exact ht
  have h_basis (i : ι) : genTangentMap hp hq z' hz ht (φ.hom ∘ (Pi.single i (1 : K))) =
      φ.hom ∘ genTangentMap hp hq z' hz (genDualBase_eq K) (Pi.single i 1) :=
    genTangentMap_baseChange hp hq φ.hom hz hz' (genDualBase_eq K) ht' (Pi.single i 1)
  have h_c : c = ∑ i, c i • (φ.hom ∘ (Pi.single i (1 : K)) : ι → C) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h_lin : genTangentMap hp hq z' hz ht c =
      ∑ i, c i • genTangentMap hp hq z' hz ht (φ.hom ∘ (Pi.single i (1 : K))) := by
    conv_lhs => rw [h_c]
    exact (map_sum (genTangentMapₗ hp hq z' hz hz' ht) _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ (genTangentMapₗ hp hq z' hz hz' ht).map_smul _ _)
  rw [h_lin]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, h_basis, Function.comp_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.map_apply, LinearMap.toMatrix'_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-! ### Integral tangent vectors -/

omit [Fintype ι'] [ModuleObj O B] in
/-- **The coordinates of corresponding integral tangent vectors.** If the integral tangent
vector `y'` of `B` restricts on the generic fibre to the tangent vector corresponding to the
restriction of the integral tangent vector `y` of `A`, its coordinates are the tangent map
applied to the coordinates of `y`. -/
lemma lieCoords_eq_genTangentMap (hz : IsLieChart A (genericBase K) V z m)
    {y : Over.mk (intDualBase K) ⟶ A} (hy : IsIntegralTangent A y)
    {y' : Over.mk (intDualBase K) ⟶ B}
    (h : genericTangent B y' = genPush hp hq (genDualBase_eq K) (genericTangent A y)) :
    lieCoords B z' y' = genTangentMap hp hq z' hz (genDualBase_eq K) (lieCoords A z y) := by
  funext j
  simp only [lieCoords]
  rw [h]
  exact snd_tangentCoords_genPush hp hq hz (genDualBase_eq K)
    hy.isInfinitesimal_genericTangent j


end GenHom

end New.Arakelov

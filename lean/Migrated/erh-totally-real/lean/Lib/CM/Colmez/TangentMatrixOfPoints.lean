import Lib.CM.Colmez.GenericHomTangent
import Lib.CM.Colmez.TangentMap

/-!
# The matrix of a tangent map is determined by the map on tangent vectors

The tangent maps `tangentMapₗ f` (of a homomorphism `f : A ⟶ B` of group objects over `𝓞 K`) and
`GenHom.genTangentMapₗ` (of a homomorphism from the generic fibre) are defined through a chart at
the origin `IsLieChart A … m` for the action of a ring `O`. Their matrices are characterised by
the effect on the coordinates of tangent vectors, in terms that do not mention `O`:

* `toMatrix'_tangentMapₗ_eq_iff`: the matrix is `M` iff every infinitesimal point `y` of `A` over
  the dual numbers satisfies `dz'_j (y ≫ f) = Σ_k M j k · dz_k (y)`;
* `toMatrix'_genTangentMapₗ_eq_iff`: the same for a point `y'` of the generic fibre `X`, with
  `p ∘ y'` in `A` and `q ∘ y'` in `B`.

So the tangent matrices computed for the action of a CM order and for the canonical action of
`ℤ` (in the charts of `isLieChart_int`) are the same matrices.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
  {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B]
  {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] {V : A.left.Opens}
  {z : ι → Γ(A.left, V)} {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
  {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)}
  {C : Type} [CommRing C] {φ : of K ⟶ of C}
  {t : Spec (of (TrivSqZeroExt C C)) ⟶ Spec (of (𝓞 K))}

/-- **The matrix of the tangent map of a homomorphism, from tangent vectors.** -/
theorem toMatrix'_tangentMapₗ_eq_iff (f : A ⟶ B) [IsAdditive f]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (M : Matrix ι' ι C) :
    LinearMap.toMatrix' (tangentMapₗ f z' hz hz' ht) = M ↔
      ∀ y : Over.mk t ⟶ A, IsInfinitesimal (dualFst C) y → ∀ j,
        (tangentCoords z' (y ≫ f) j).snd = ∑ k, M j k * (tangentCoords z y k).snd := by
  constructor
  · intro hM y hy j
    rw [snd_tangentCoords_comp_hom f hz ht hy j]
    have h := congrFun (LinearMap.toMatrix'_mulVec (tangentMapₗ f z' hz hz' ht)
      (fun i ↦ (tangentCoords z y i).snd)) j
    rw [hM] at h
    exact h.symm
  · intro h
    rw [← LinearMap.toMatrix'_toLin' M]
    congr 1
    apply LinearMap.ext
    intro c
    funext j
    have h1 := h (tangentOf hz ht c) (isInfinitesimal_tangentOf hz ht c) j
    simp only [snd_tangentCoords_tangentOf] at h1
    exact h1

variable {X : Over (Spec (of K))} [AddObj X] [ModuleObj O X]
  {p : (Over.map (genericBase K)).obj X ⟶ A} {q : (Over.map (genericBase K)).obj X ⟶ B}

/-- **The matrix of the tangent map of a homomorphism from the generic fibre, from tangent
vectors of the generic fibre.** -/
theorem toMatrix'_genTangentMapₗ_eq_iff (hp : IsGroupBaseChange (R := O) (genericBase K) p)
    (hq : IsAdditivePush q) (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (M : Matrix ι' ι C) :
    LinearMap.toMatrix' (GenHom.genTangentMapₗ hp hq z' hz hz' ht) = M ↔
      ∀ y' : Over.mk (Spec.map (φ ≫ ofHom (inlHom C C))) ⟶ X,
        IsInfinitesimal (dualFst C) (pushPoint p ht y') → ∀ j,
        (tangentCoords z' (pushPoint q ht y') j).snd =
          ∑ k, M j k * (tangentCoords z (pushPoint p ht y') k).snd := by
  constructor
  · intro hM y' hy j
    rw [← GenHom.genPush_pushPoint hp hq ht y', GenHom.snd_tangentCoords_genPush hp hq hz ht hy j]
    have h := congrFun (LinearMap.toMatrix'_mulVec (GenHom.genTangentMapₗ hp hq z' hz hz' ht)
      (fun i ↦ (tangentCoords z (pushPoint p ht y') i).snd)) j
    rw [hM] at h
    exact h.symm
  · intro h
    rw [← LinearMap.toMatrix'_toLin' M]
    congr 1
    apply LinearMap.ext
    intro c
    funext j
    obtain ⟨y', hy'⟩ := exists_pushPoint_eq hp ht (tangentOf hz ht c)
    have h1 := h y' (hy' ▸ isInfinitesimal_tangentOf hz ht c) j
    rw [hy'] at h1
    simp only [snd_tangentCoords_tangentOf] at h1
    change (tangentCoords z' (GenHom.genPush hp hq ht (tangentOf hz ht c)) j).snd = _
    rw [← hy', GenHom.genPush_pushPoint]
    exact h1

/-- `M` is the matrix of the tangent map of `f` over `K` in the coordinates `z`, `z'`: every
infinitesimal point `y` of `A` over the dual numbers of `K` has `dz'_j (y ≫ f) = Σ_k M j k dz_k y`.
The definition does not mention a ring of operators. -/
def HasTangentMatrix {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B] {ι ι' : Type}
    [Fintype ι]
    {V : A.left.Opens} (z : ι → Γ(A.left, V)) {V' : B.left.Opens} (z' : ι' → Γ(B.left, V'))
    (f : A ⟶ B) (M : Matrix ι' ι K) : Prop :=
  ∀ y : Over.mk (genDualBase K) ⟶ A, IsInfinitesimal (dualFst K) y → ∀ j,
    (tangentCoords z' (y ≫ f) j).snd = ∑ k, M j k * (tangentCoords z y k).snd

/-- `HasTangentMatrix` is the statement that the matrix of `tangentMapₗ` is `M`, for charts over
any ring of operators. -/
theorem hasTangentMatrix_iff (f : A ⟶ B) [IsAdditive f]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (M : Matrix ι' ι K) :
    HasTangentMatrix z z' f M ↔
      LinearMap.toMatrix' (tangentMapₗ f z' hz hz' (genDualBase_eq K)) = M :=
  (toMatrix'_tangentMapₗ_eq_iff f hz hz' (genDualBase_eq K) M).symm

/-- `M` is the matrix over `K` of the tangent map of the morphism `q` from the generic fibre `X`
of `A` to `B`, in terms of tangent vectors of `X`. No ring of operators is mentioned. -/
def HasGenTangentMatrix {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
    {X : Over (Spec (of K))} {ι ι' : Type} [Fintype ι] {V : A.left.Opens}
    (z : ι → Γ(A.left, V)) {V' : B.left.Opens} (z' : ι' → Γ(B.left, V'))
    (p : (Over.map (genericBase K)).obj X ⟶ A) (q : (Over.map (genericBase K)).obj X ⟶ B)
    (M : Matrix ι' ι K) : Prop :=
  ∀ y' : Over.mk (Spec.map (𝟙 (of K) ≫ ofHom (inlHom K K))) ⟶ X,
    IsInfinitesimal (dualFst K) (pushPoint p (genDualBase_eq K) y') → ∀ j,
    (tangentCoords z' (pushPoint q (genDualBase_eq K) y') j).snd =
      ∑ k, M j k * (tangentCoords z (pushPoint p (genDualBase_eq K) y') k).snd

/-- `HasGenTangentMatrix` is the statement that the matrix of `GenHom.genTangentMapₗ` is `M`, for
charts and base changes over any ring of operators. -/
theorem hasGenTangentMatrix_iff (hp : IsGroupBaseChange (R := O) (genericBase K) p)
    (hq : IsAdditivePush q) (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart B (genericBase K) V' z' m') (M : Matrix ι' ι K) :
    HasGenTangentMatrix z z' p q M ↔
      LinearMap.toMatrix' (GenHom.genTangentMapₗ hp hq z' hz hz' (genDualBase_eq K)) = M :=
  (toMatrix'_genTangentMapₗ_eq_iff hp hq hz hz' (genDualBase_eq K) M).symm

end New.Arakelov

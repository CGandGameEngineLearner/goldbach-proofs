import Lib.CM.Colmez.TangentMap

/-!
# Functoriality of the tangent map in charts

For additive morphisms of commutative group schemes over `Spec 𝓞 K` with charts at the origins of
the generic fibres (erh-15's `tangentMap`, `tangentMapₗ`):

* `tangentMap_comp`, `toMatrix'_tangentMapₗ_comp`: the tangent map of `f ≫ g` is the composite of
  the tangent maps; in matrices, the product;
* `tangentMap_smul_id`, `toMatrix'_tangentMapₗ_smul_id`: the tangent map of the endomorphism
  `a • 𝟙 A` (`a` in a ring `O` acting on `A`) is the matrix `m a` of the chart;
* `single_mul_mem_range_of_diagonal`: if the tangent map of `f : A ⟶ B` is `diag c` in the
  charts, the `i`-th coordinate vector is in the Lie lattice of `A`, and the multiples of the
  `i`-th coordinate vector in the Lie lattice of `B` are the integral ones, then `c i` is an
  integer of `K`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] {A B D : Over (Spec (of (𝓞 K)))} [AddObj A]
  [AddObj B] [AddObj D] {O : Type} [Ring O] [ModuleObj O A] [ModuleObj O B] [ModuleObj O D]
  {ι ι' ι'' : Type} [Fintype ι] [Fintype ι'] [Fintype ι'']
  {V : A.left.Opens} {z : ι → Γ(A.left, V)} {V' : B.left.Opens} {z' : ι' → Γ(B.left, V')}
  {V'' : D.left.Opens} {z'' : ι'' → Γ(D.left, V'')}
  {m : O → Matrix ι ι (of K)} {m' : O → Matrix ι' ι' (of K)} {m'' : O → Matrix ι'' ι'' (of K)}
  {C : Type} [CommRing C] {φ : of K ⟶ of C}
  {t : Spec (of (TrivSqZeroExt C C)) ⟶ Spec (of (𝓞 K))}

omit [ModuleObj O D] [Fintype ι''] in
/-- **The tangent map of a composite.** -/
lemma tangentMap_comp (f : A ⟶ B) (g : B ⟶ D) [IsAdditive f] [IsAdditive g] [IsAdditive (f ≫ g)]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    tangentMap (f ≫ g) z'' hz ht c = tangentMap g z'' hz' ht (tangentMap f z' hz ht c) := by
  funext j
  change (tangentCoords z'' (tangentOf hz ht c ≫ (f ≫ g)) j).snd =
    (tangentCoords z'' (tangentOf hz' ht (tangentMap f z' hz ht c) ≫ g) j).snd
  rw [tangentOf_tangentMap f hz hz' ht c, Category.assoc]

/-- The matrix of the tangent map of a composite is the product of the matrices. -/
lemma toMatrix'_tangentMapₗ_comp [DecidableEq ι] [DecidableEq ι'] (f : A ⟶ B) (g : B ⟶ D)
    [IsAdditive f] [IsAdditive g] [IsAdditive (f ≫ g)]
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' z' m')
    (hz'' : IsLieChart D (genericBase K) V'' z'' m'')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) :
    LinearMap.toMatrix' (tangentMapₗ (f ≫ g) z'' hz hz'' ht) =
      LinearMap.toMatrix' (tangentMapₗ g z'' hz' hz'' ht) *
        LinearMap.toMatrix' (tangentMapₗ f z' hz hz' ht) := by
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  apply LinearMap.ext
  intro c
  exact tangentMap_comp f g hz hz' ht c

omit [Fintype ι] in
/-- **The tangent map of the action of `a`** is the matrix of `a` in the chart. -/
lemma tangentMap_smul_id [Fintype ι] (a : O) [IsAdditive (a • 𝟙 A)]
    (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    tangentMap (a • 𝟙 A) z hz ht c = ((m a).map φ.hom).mulVec c := by
  funext j
  have hy := isInfinitesimal_tangentOf hz ht c
  change (tangentCoords z (tangentOf hz ht c ≫ (a • 𝟙 A)) j).snd = _
  rw [ModuleObj.comp_smul, Category.comp_id, hz.tangentCoords_smul ht hy a]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, snd_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tangentCoords_eq_inr_snd hz ht hy k, snd_tangentCoords_tangentOf]
  change ((inl (φ.hom (m a j k)) : TrivSqZeroExt C C) * inr (c k)).snd = _
  simp [mul_comm]

/-- Over `K`, the matrix of the tangent map of the action of `a` is `m a`. -/
lemma toMatrix'_tangentMapₗ_smul_id [DecidableEq ι] (a : O) [IsAdditive (a • 𝟙 A)]
    (hz : IsLieChart A (genericBase K) V z m) :
    LinearMap.toMatrix' (tangentMapₗ (a • 𝟙 A) z hz hz (genDualBase_eq K)) = m a := by
  have h : tangentMapₗ (a • 𝟙 A) z hz hz (genDualBase_eq K) = Matrix.toLin' (m a) := by
    apply LinearMap.ext
    intro c
    change tangentMap (a • 𝟙 A) z hz (genDualBase_eq K) c = (m a).mulVec c
    rw [tangentMap_smul_id a hz (genDualBase_eq K) c]
    congr 1
  rw [h, LinearMap.toMatrix'_toLin']

/-- **Integrality of a diagonal tangent entry.** -/
lemma single_mul_mem_range_of_diagonal [DecidableEq ι] (f : A ⟶ B) [IsAdditive f]
    {zB : ι → Γ(B.left, V')} {mB : O → Matrix ι ι (of K)}
    (hz : IsLieChart A (genericBase K) V z m) (hz' : IsLieChart B (genericBase K) V' zB mB)
    {c : ι → K}
    (hc : LinearMap.toMatrix' (tangentMapₗ f zB hz hz' (genDualBase_eq K)) = Matrix.diagonal c)
    (i : ι) (hA : (Pi.single i 1 : ι → K) ∈ lieLattice A z)
    (hB : ∀ x : K, (Pi.single i x : ι → K) ∈ lieLattice B zB →
      x ∈ (algebraMap (𝓞 K) K).range) :
    c i ∈ (algebraMap (𝓞 K) K).range := by
  apply hB
  have h := map_tangentMap_lieLattice_le f hz hz' (Submodule.mem_map_of_mem hA)
  have h2 : tangentMapₗ f zB hz hz' (genDualBase_eq K) (Pi.single i 1) = Pi.single i (c i) := by
    have h3 := congrArg (fun M ↦ Matrix.mulVec M (Pi.single i (1 : K))) hc
    simp only [LinearMap.toMatrix'_mulVec] at h3
    rw [h3]
    funext j
    rw [Matrix.mulVec_diagonal]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  change tangentMapₗ f zB hz hz' (genDualBase_eq K) (Pi.single i 1) ∈ lieLattice B zB at h
  rwa [h2] at h

end New.Arakelov

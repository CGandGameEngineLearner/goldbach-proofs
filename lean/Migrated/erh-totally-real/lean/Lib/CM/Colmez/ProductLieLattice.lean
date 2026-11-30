import Lib.CM.Colmez.ProductLieChart
import Lib.CM.Colmez.DegreeProduct

/-!
# The Lie lattice of a product

For commutative group schemes `A`, `B` over `Spec 𝓞 K` with charts `z_A`, `z_B` at the origin
of their generic fibres, the Lie lattice of `A ⊗ B` in the product chart is the product of the
Lie lattices (`lieLattice_prod`): an integral tangent vector of the product is a pair of
integral tangent vectors, and its coordinates are those of the pair (`lieCoords_prodChart`).
The product of two smooth group schemes is smooth (`smoothOfRelativeDimension_prod`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry CommRingCat MonoidalCategory CartesianMonoidalCategory
  NumberField TrivSqZeroExt

variable {K : Type} [Field K] [NumberField K] {A B : Over (Spec (of (𝓞 K)))} [AddObj A]
  [AddObj B] {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
  {VA : A.left.Opens} {VB : B.left.Opens} {zA : ιA → Γ(A.left, VA)} {zB : ιB → Γ(B.left, VB)}
  {mA : ℤ → Matrix ιA ιA (of K)} {mB : ℤ → Matrix ιB ιB (of K)}

omit [NumberField K] [AddObj A] [AddObj B] [Fintype ιA] [Fintype ιB] in
/-- The product of two smooth schemes over `Spec 𝓞 K` is smooth. -/
lemma smoothOfRelativeDimension_prod {dA dB : ℕ} (hA : SmoothOfRelativeDimension dA A.hom)
    (hB : SmoothOfRelativeDimension dB B.hom) :
    SmoothOfRelativeDimension (dB + dA) (A ⊗ B).hom :=
  inferInstanceAs (SmoothOfRelativeDimension (dB + dA)
    (Limits.pullback.fst A.hom B.hom ≫ A.hom))

omit [NumberField K] [Fintype ιA] [Fintype ιB] in
/-- The zero point is the pair of zero points. -/
lemma lift_zero_zero {T : Over (Spec (of (𝓞 K)))} :
    lift (0 : T ⟶ A) (0 : T ⟶ B) = 0 :=
  CartesianMonoidalCategory.hom_ext _ _
    (by rw [lift_fst, AddMonObj.zero_comp]) (by rw [lift_snd, AddMonObj.zero_comp])

variable [DecidableEq ιA] [DecidableEq ιB]

omit [DecidableEq ιA] [DecidableEq ιB] in
/-- **The coordinates of an integral tangent vector of the product** in the product chart. -/
lemma lieCoords_prodChart (hzA : IsLieChart A (genericBase K) VA zA mA)
    (hzB : IsLieChart B (genericBase K) VB zB mB) {Y : Over.mk (intDualBase K) ⟶ A ⊗ B}
    (hY : IsIntegralTangent (A ⊗ B) Y) :
    lieCoords (A ⊗ B) (prodChart zA zB) Y =
      Sum.elim (lieCoords A zA (Y ≫ fst A B)) (lieCoords B zB (Y ≫ snd A B)) := by
  have hz := hzA.prod hzB
  have h0 : LandsIn (0 : Over.mk (genDualBase K) ⟶ A ⊗ B).left (prodOpen VA VB) :=
    hz.zero_landsIn (inlHom_comp_genericBase K)
  have h_inf := hY.isInfinitesimal_genericTangent
  have h_in : LandsIn (genericTangent (A ⊗ B) Y).left (prodOpen VA VB) :=
    (isSqZeroExt_fstHom (R := K) (M := K)).landsIn_of_comp
      (by rw [h_inf.map_comp_left]; exact h0.comp _)
  have h := tangentCoords_prodChart (zA := zA) (zB := zB) h_in h0
  funext s
  simp only [lieCoords]
  rw [h]
  rcases s with i | j <;> rfl

omit [DecidableEq ιA] [DecidableEq ιB] in
/-- **The Lie lattice of a product is the product of the Lie lattices.** -/
theorem lieLattice_prod (hzA : IsLieChart A (genericBase K) VA zA mA)
    (hzB : IsLieChart B (genericBase K) VB zB mB) :
    lieLattice (A ⊗ B) (prodChart zA zB) = prodLattice (lieLattice A zA) (lieLattice B zB) := by
  ext c
  rw [mem_lieLattice_iff _ _ (hzA.prod hzB), mem_prodLattice, mem_lieLattice_iff A zA hzA,
    mem_lieLattice_iff B zB hzB]
  constructor
  · rintro ⟨Y, hY, rfl⟩
    rw [lieCoords_prodChart hzA hzB hY]
    exact ⟨⟨Y ≫ fst A B, isInfinitesimal_comp_fst hY, rfl⟩,
      ⟨Y ≫ snd A B, isInfinitesimal_comp_snd hY, rfl⟩⟩
  · rintro ⟨⟨yA, hyA, hA⟩, ⟨yB, hyB, hB⟩⟩
    have hY : IsIntegralTangent (A ⊗ B) (lift yA yB) := by
      unfold IsIntegralTangent IsInfinitesimal at hyA hyB ⊢
      rw [comp_lift, hyA, hyB]
      exact lift_zero_zero
    refine ⟨lift yA yB, hY, ?_⟩
    rw [lieCoords_prodChart hzA hzB hY, lift_fst, lift_snd, hA, hB]
    funext s
    rcases s with i | j <;> rfl

end New.Arakelov

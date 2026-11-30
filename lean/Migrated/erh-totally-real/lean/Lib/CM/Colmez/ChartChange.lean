import Lib.CM.Colmez.LieLattice

/-!
# Change of chart for the Lie lattice

Let `A` be a commutative group scheme over `Spec 𝓞 K` and `z`, `z'` two charts at the origin of
its generic fibre (`New.IsLieChart` over the generic point). Let `C` be a `K`-algebra
(`φ : K → C`). A tangent vector of `A` over `C` (a point with values in the dual numbers `C[ε]`
that vanishes modulo `ε`) is determined by its coordinates `c ε` in the chart `z`, and every
`c ∈ ι → C` occurs (`existsUnique_tangent`). Reading the tangent vector with coordinates `c` in
the chart `z'` gives the map `chartChange`, which is a `C`-linear isomorphism
(`chartChangeEquiv`).

For `C = K`: the coordinates of an integral tangent vector in the two charts correspond
(`lieCoords_eq_chartChange`), hence the Lie lattice in the chart `z'` is the image of the Lie
lattice in the chart `z` (`map_chartChangeEquiv_lieLattice`).

The base point of `C[ε]` is a parameter `t` with a proof `ht` that it is the composite
`Spec C[ε] → Spec C → Spec K → Spec 𝓞 K`, as in `New.IsLieChart`; for `C = K` it is
`genDualBase K` (`inlHom_comp_genericBase`).
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {O : Type} [Ring O] [ModuleObj O A] {m : O → Matrix ι ι (of K)}
  {C : Type} [CommRing C] {φ : of K ⟶ of C}
  {t : Spec (of (TrivSqZeroExt C C)) ⟶ Spec (of (𝓞 K))}

/-- The reduction `C[ε] → C`. -/
abbrev dualFst (C : Type) [CommRing C] : of (TrivSqZeroExt C C) ⟶ of C :=
  ofHom (fstHom C C C).toRingHom

/-- The coordinates of a tangent vector over `C` are multiples of `ε`. -/
lemma tangentCoords_eq_inr_snd (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t)
    {y : Over.mk t ⟶ A} (hy : IsInfinitesimal (dualFst C) y) (i : ι) :
    tangentCoords z y i = inr (tangentCoords z y i).snd := by
  have h0 : (tangentCoords z y i).fst = 0 :=
    IsEtaleChart.map_tangentCoords_eq_zero (z := z) (hz.zero_landsIn ht) hy i
  ext
  · rw [h0, fst_inr]
  · rw [snd_inr]

/-- **Tangent vectors in a chart.** For every `c ∈ ι → C` there is exactly one tangent vector of
`A` over `C` with coordinates `c ε` in the chart `z`. -/
lemma existsUnique_tangent (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    ∃! y : Over.mk t ⟶ A, IsInfinitesimal (dualFst C) y ∧
      ∀ i, (tangentCoords z y i).snd = c i := by
  have h := IsEtaleChart.existsUnique_tangentCoords_eq hz.isEtaleChart (hz.zero_landsIn ht)
    (isSqZeroExt_fstHom (R := C) (M := C)) (fun i ↦ (inr (c i) : TrivSqZeroExt C C))
    (fun k ↦ fst_inr C (c k))
  refine (existsUnique_congr fun y ↦ ?_).1 h
  refine and_congr_right fun hy ↦ ⟨fun h_eq i ↦ by rw [h_eq, snd_inr], fun h_snd ↦ ?_⟩
  funext i
  rw [tangentCoords_eq_inr_snd hz ht hy i, h_snd i]

/-- The tangent vector over `C` with coordinates `c ε` in the chart `z`. -/
def tangentOf (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    Over.mk t ⟶ A :=
  (existsUnique_tangent hz ht c).choose

lemma isInfinitesimal_tangentOf (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    IsInfinitesimal (dualFst C) (tangentOf hz ht c) :=
  (existsUnique_tangent hz ht c).choose_spec.1.1

lemma snd_tangentCoords_tangentOf (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) (i : ι) :
    (tangentCoords z (tangentOf hz ht c) i).snd = c i :=
  (existsUnique_tangent hz ht c).choose_spec.1.2 i

/-- A tangent vector is the one with its coordinates. -/
lemma eq_tangentOf (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t)
    {y : Over.mk t ⟶ A} (hy : IsInfinitesimal (dualFst C) y) :
    y = tangentOf hz ht (fun i ↦ (tangentCoords z y i).snd) :=
  (existsUnique_tangent hz ht _).unique ⟨hy, fun _ ↦ rfl⟩
    ⟨isInfinitesimal_tangentOf hz ht _, snd_tangentCoords_tangentOf hz ht _⟩

omit [Fintype ι] [NumberField K] in
/-- A sum of tangent vectors is a tangent vector. -/
lemma isInfinitesimal_dualFst_add {y x : Over.mk t ⟶ A}
    (hy : IsInfinitesimal (dualFst C) y) (hx : IsInfinitesimal (dualFst C) x) :
    IsInfinitesimal (dualFst C) (y + x) := by
  unfold IsInfinitesimal at hy hx ⊢
  rw [comp_add, hy, hx, add_zero]

lemma tangentOf_add (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c c' : ι → C) :
    tangentOf hz ht (c + c') = tangentOf hz ht c + tangentOf hz ht c' := by
  refine (existsUnique_tangent hz ht (c + c')).unique
    ⟨isInfinitesimal_tangentOf hz ht _, snd_tangentCoords_tangentOf hz ht _⟩
    ⟨isInfinitesimal_dualFst_add (isInfinitesimal_tangentOf hz ht c)
      (isInfinitesimal_tangentOf hz ht c'), fun i ↦ ?_⟩
  rw [hz.tangentCoords_add ht (isInfinitesimal_tangentOf hz ht c)
    (isInfinitesimal_tangentOf hz ht c'), Pi.add_apply, snd_add,
    snd_tangentCoords_tangentOf, snd_tangentCoords_tangentOf, Pi.add_apply]

omit [Fintype ι] [AddObj A] in
/-- The rescaling `ε ↦ a ε` of the dual numbers over `C`, for `a` in `C`, over the base. -/
def dualScale (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (a : C) :
    Over.mk t ⟶ Over.mk t :=
  Over.homMk (Spec.map (ofHom (epsScale C a))) (by
    change Spec.map _ ≫ t = t
    rw [← ht, ← Spec.map_comp_assoc, Category.assoc, ← CommRingCat.ofHom_comp,
      epsScale_comp_inlHom])

lemma tangentOf_smul (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (a : C) (c : ι → C) :
    tangentOf hz ht (a • c) = dualScale ht a ≫ tangentOf hz ht c := by
  have h_inf : IsInfinitesimal (dualFst C) (dualScale ht a ≫ tangentOf hz ht c) :=
    IsInfinitesimal.precomp (isInfinitesimal_tangentOf hz ht c) (dualScale ht a) rfl (𝟙 _) (by
      rw [Category.comp_id, ← CommRingCat.ofHom_comp, fstHom_comp_epsScale])
  refine (existsUnique_tangent hz ht (a • c)).unique
    ⟨isInfinitesimal_tangentOf hz ht _, snd_tangentCoords_tangentOf hz ht _⟩ ⟨h_inf, fun i ↦ ?_⟩
  have h := IsEtaleChart.tangentCoords_comp (z := z) (hz.zero_landsIn ht)
    (isInfinitesimal_tangentOf hz ht c) (dualScale ht a) rfl
  rw [h]
  simp [epsScale, snd_tangentCoords_tangentOf]

variable {ι' : Type} [Fintype ι'] {V' : A.left.Opens} (z' : ι' → Γ(A.left, V'))
  {m' : O → Matrix ι' ι' (of K)}

/-- The change of chart on tangent vectors over `C`: the coordinates in the chart `z'` of the
tangent vector with coordinates `c` in the chart `z`. -/
def chartChange (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) : ι' → C :=
  fun j ↦ (tangentCoords z' (tangentOf hz ht c) j).snd

lemma chartChange_add (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart A (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c c' : ι → C) :
    chartChange z' hz ht (c + c') = chartChange z' hz ht c + chartChange z' hz ht c' := by
  funext j
  simp only [chartChange, Pi.add_apply]
  rw [tangentOf_add, hz'.tangentCoords_add ht (isInfinitesimal_tangentOf hz ht c)
    (isInfinitesimal_tangentOf hz ht c'), Pi.add_apply, snd_add]

lemma chartChange_smul (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart A (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (a : C) (c : ι → C) :
    chartChange z' hz ht (a • c) = a • chartChange z' hz ht c := by
  funext j
  have h := IsEtaleChart.tangentCoords_comp (z := z') (hz'.zero_landsIn ht)
    (isInfinitesimal_tangentOf hz ht c) (dualScale ht a) rfl
  simp only [chartChange, Pi.smul_apply]
  rw [tangentOf_smul, h]
  simp [epsScale]

lemma chartChange_chartChange (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart A (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    chartChange z hz' ht (chartChange z' hz ht c) = c := by
  have h : tangentOf hz ht c = tangentOf hz' ht (chartChange z' hz ht c) :=
    eq_tangentOf hz' ht (isInfinitesimal_tangentOf hz ht c)
  funext i
  simp only [chartChange]
  rw [← h]
  exact snd_tangentCoords_tangentOf hz ht c i

/-- **The change of chart is a `C`-linear isomorphism** of the coordinate spaces of two charts
at the origin of the generic fibre, for tangent vectors over any `K`-algebra `C`. -/
def chartChangeEquiv (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart A (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) : (ι → C) ≃ₗ[C] (ι' → C) where
  toFun := chartChange z' hz ht
  map_add' := chartChange_add z' hz hz' ht
  map_smul' := chartChange_smul z' hz hz' ht
  invFun := chartChange z hz' ht
  left_inv := chartChange_chartChange z' hz hz' ht
  right_inv := chartChange_chartChange z hz' hz ht

/-! ### Base change of tangent vectors and the matrix of the change of chart -/

/-- The ring homomorphism `C[ε] → C'[ε]` of dual numbers induced by `χ : C → C'`. -/
def dualMap {C C' : Type} [CommRing C] [CommRing C'] (χ : C →+* C') :
    TrivSqZeroExt C C →+* TrivSqZeroExt C' C' where
  toFun x := inl (χ x.fst) + inr (χ x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, snd_mul, fst_add, fst_inl, fst_inr, add_zero,
        map_add, map_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp only [snd_add, snd_inl, snd_inr, zero_add, map_add]

section BaseChange

variable {C' : Type} [CommRing C'] (χ : C →+* C')
  {t' : Spec (of (TrivSqZeroExt C' C')) ⟶ Spec (of (𝓞 K))}

lemma dualMap_comp_inlHom : (dualMap χ).comp (inlHom C C) = (inlHom C' C').comp χ :=
  RingHom.ext fun x ↦ by
    change dualMap χ (inl x) = inl (χ x)
    simp [dualMap]

lemma fstHom_comp_dualMap :
    (fstHom C' C' C').toRingHom.comp (dualMap χ) = χ.comp (fstHom C C C).toRingHom :=
  RingHom.ext fun x ↦ by
    change (dualMap χ x).fst = χ x.fst
    simp [dualMap]

lemma snd_dualMap (x : TrivSqZeroExt C C) : (dualMap χ x).snd = χ x.snd := by
  simp [dualMap]

omit [Fintype ι] [AddObj A] in
/-- The base change `Spec C'[ε] → Spec C[ε]` over `Spec 𝓞 K`. -/
def dualBaseChange (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t)
    (ht' : Spec.map ((φ ≫ ofHom χ) ≫ ofHom (inlHom C' C')) ≫ genericBase K = t') :
    Over.mk t' ⟶ Over.mk t :=
  Over.homMk (Spec.map (ofHom (dualMap χ))) (by
    change Spec.map _ ≫ t = t'
    rw [← ht, ← ht', ← Spec.map_comp_assoc, Category.assoc, ← CommRingCat.ofHom_comp,
      dualMap_comp_inlHom, CommRingCat.ofHom_comp, Category.assoc])

/-- **Base change of tangent vectors.** The base change to `C'` of the tangent vector over `C`
with coordinates `c` is the tangent vector over `C'` with coordinates `χ ∘ c`. -/
lemma tangentOf_baseChange (hz : IsLieChart A (genericBase K) V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t)
    (ht' : Spec.map ((φ ≫ ofHom χ) ≫ ofHom (inlHom C' C')) ≫ genericBase K = t') (c : ι → C) :
    tangentOf hz ht' (χ ∘ c) = dualBaseChange χ ht ht' ≫ tangentOf hz ht c := by
  have h_inf : IsInfinitesimal (dualFst C') (dualBaseChange χ ht ht' ≫ tangentOf hz ht c) :=
    IsInfinitesimal.precomp (isInfinitesimal_tangentOf hz ht c) (dualBaseChange χ ht ht') rfl
      (ofHom χ) (by rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, fstHom_comp_dualMap])
  refine (existsUnique_tangent hz ht' (χ ∘ c)).unique
    ⟨isInfinitesimal_tangentOf hz ht' _, snd_tangentCoords_tangentOf hz ht' _⟩ ⟨h_inf, fun i ↦ ?_⟩
  have h := IsEtaleChart.tangentCoords_comp (z := z) (hz.zero_landsIn ht)
    (isInfinitesimal_tangentOf hz ht c) (dualBaseChange χ ht ht') rfl
  rw [h]
  simp [snd_dualMap, snd_tangentCoords_tangentOf]

/-- **The change of chart commutes with base change.** -/
lemma chartChange_baseChange (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart A (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t)
    (ht' : Spec.map ((φ ≫ ofHom χ) ≫ ofHom (inlHom C' C')) ≫ genericBase K = t') (c : ι → C) :
    chartChange z' hz ht' (χ ∘ c) = χ ∘ chartChange z' hz ht c := by
  funext j
  have h := IsEtaleChart.tangentCoords_comp (z := z') (hz'.zero_landsIn ht)
    (isInfinitesimal_tangentOf hz ht c) (dualBaseChange χ ht ht') rfl
  simp only [chartChange, Function.comp_apply]
  rw [tangentOf_baseChange χ hz ht ht', h]
  simp [snd_dualMap]

end BaseChange

/-- The dual numbers over `K` lie over the generic point, in the form used above. -/
lemma genDualBase_eq (K : Type) [Field K] [NumberField K] :
    Spec.map (𝟙 (of K) ≫ ofHom (inlHom K K)) ≫ genericBase K = genDualBase K := by
  rw [Category.id_comp]
  exact inlHom_comp_genericBase K

/-- **The matrix of the change of chart.** Over any `K`-algebra `C` (`φ : K → C`) the change of
chart on tangent vectors is given by the image under `φ` of the matrix of the change of chart
over `K`. -/
theorem chartChange_eq_mulVec [DecidableEq ι] (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart A (genericBase K) V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ genericBase K = t) (c : ι → C) :
    chartChange z' hz ht c =
      ((LinearMap.toMatrix' (chartChangeEquiv z' hz hz' (genDualBase_eq K) :
        (ι → K) →ₗ[K] (ι' → K))).map φ.hom).mulVec c := by
  have ht' : Spec.map ((𝟙 (of K) ≫ ofHom φ.hom) ≫ ofHom (inlHom C C)) ≫ genericBase K = t := by
    rw [Category.id_comp]
    exact ht
  have h_basis (i : ι) : chartChange z' hz ht (φ.hom ∘ (Pi.single i (1 : K))) =
      φ.hom ∘ chartChange z' hz (genDualBase_eq K) (Pi.single i 1) :=
    chartChange_baseChange z' φ.hom hz hz' (genDualBase_eq K) ht' (Pi.single i 1)
  have h_c : c = ∑ i, c i • (φ.hom ∘ (Pi.single i (1 : K)) : ι → C) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h_lin : chartChange z' hz ht c =
      ∑ i, c i • chartChange z' hz ht (φ.hom ∘ (Pi.single i (1 : K))) := by
    conv_lhs => rw [h_c]
    exact (map_sum (chartChangeEquiv z' hz hz' ht) _ _).trans
      (Finset.sum_congr rfl fun i _ ↦ (chartChangeEquiv z' hz hz' ht).map_smul _ _)
  rw [h_lin]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, h_basis, Function.comp_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.map_apply, LinearMap.toMatrix'_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-! ### The Lie lattices of two charts -/

omit [Fintype ι'] in
/-- **The coordinates of an integral tangent vector in two charts correspond under the change
of chart.** -/
lemma lieCoords_eq_chartChange (hz : IsLieChart A (genericBase K) V z m)
    {y : Over.mk (intDualBase K) ⟶ A} (hy : IsIntegralTangent A y) :
    lieCoords A z' y = chartChange z' hz (genDualBase_eq K) (lieCoords A z y) := by
  have h : genericTangent A y = tangentOf hz (genDualBase_eq K) (lieCoords A z y) :=
    eq_tangentOf hz (genDualBase_eq K) hy.isInfinitesimal_genericTangent
  funext j
  simp only [lieCoords, chartChange]
  rw [← h]

/-- **The Lie lattices of two charts correspond under the change of chart.** -/
theorem map_chartChangeEquiv_lieLattice (hz : IsLieChart A (genericBase K) V z m)
    (hz' : IsLieChart A (genericBase K) V' z' m') :
    (lieLattice A z).map
        ((chartChangeEquiv z' hz hz' (genDualBase_eq K) :
          (ι → K) →ₗ[K] (ι' → K)).restrictScalars (𝓞 K)) =
      lieLattice A z' := by
  ext c'
  rw [Submodule.mem_map, mem_lieLattice_iff A z' hz']
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (mem_lieLattice_iff A z hz).1 hc
    exact ⟨y, hy, lieCoords_eq_chartChange z' hz hy⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨lieCoords A z y, (mem_lieLattice_iff A z hz).2 ⟨y, hy, rfl⟩,
      (lieCoords_eq_chartChange z' hz hy).symm⟩

end New.Arakelov

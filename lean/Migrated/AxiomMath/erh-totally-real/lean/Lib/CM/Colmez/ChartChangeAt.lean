import Lib.CM.Colmez.ChartChange

/-!
# Change of chart for tangent vectors, over an arbitrary base point

`Lib/CM/Colmez/ChartChange.lean` treats two charts at the origin of the generic fibre of a group
scheme over `Spec 𝓞 K`. The same statements hold, with the same proofs, for two charts at the
origin over any base point `s : Spec B₀ → S` of a commutative group scheme `A` over a scheme `S`
(`New.IsLieChart A s V z m`): for every `B₀`-algebra `C`, a tangent vector of `A` over `C` is
determined by its coordinates in the chart `z`, every coordinate vector occurs
(`existsUnique_tangentAt`), and reading it in a second chart `z'` is a `C`-linear isomorphism
(`chartChangeEquivAt`). The change of chart carries the Lie matrices of the first chart to those
of the second (`chartChangeAt_mulVec`).

Used at a point of positive characteristic: `S = Spec 𝓞 K`, `B₀ = C = Ω` a field over a residue
field of `𝓞 K`.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat

variable {S : Scheme} {A : Over S} [AddObj A]
  {ι : Type} [Fintype ι] {V : A.left.Opens} {z : ι → Γ(A.left, V)}
  {O : Type} [Ring O] [ModuleObj O A] {B₀ : CommRingCat} {s : Spec B₀ ⟶ S}
  {m : O → Matrix ι ι B₀}
  {C : Type} [CommRing C] {φ : B₀ ⟶ of C}
  {t : Spec (of (TrivSqZeroExt C C)) ⟶ S}

/-- The coordinates of a tangent vector over `C` are multiples of `ε`. -/
lemma tangentCoords_eq_inr_sndAt (hz : IsLieChart A s V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t)
    {y : Over.mk t ⟶ A} (hy : IsInfinitesimal (dualFst C) y) (i : ι) :
    tangentCoords z y i = inr (tangentCoords z y i).snd := by
  have h0 : (tangentCoords z y i).fst = 0 :=
    IsEtaleChart.map_tangentCoords_eq_zero (z := z) (hz.zero_landsIn ht) hy i
  ext
  · rw [h0, fst_inr]
  · rw [snd_inr]

/-- **Tangent vectors in a chart.** For every `c ∈ ι → C` there is exactly one tangent vector of
`A` over `C` with coordinates `c ε` in the chart `z`. -/
lemma existsUnique_tangentAt (hz : IsLieChart A s V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) (c : ι → C) :
    ∃! y : Over.mk t ⟶ A, IsInfinitesimal (dualFst C) y ∧
      ∀ i, (tangentCoords z y i).snd = c i := by
  have h := IsEtaleChart.existsUnique_tangentCoords_eq hz.isEtaleChart (hz.zero_landsIn ht)
    (isSqZeroExt_fstHom (R := C) (M := C)) (fun i ↦ (inr (c i) : TrivSqZeroExt C C))
    (fun k ↦ fst_inr C (c k))
  refine (existsUnique_congr fun y ↦ ?_).1 h
  refine and_congr_right fun hy ↦ ⟨fun h_eq i ↦ by rw [h_eq, snd_inr], fun h_snd ↦ ?_⟩
  funext i
  rw [tangentCoords_eq_inr_sndAt hz ht hy i, h_snd i]

/-- The tangent vector over `C` with coordinates `c ε` in the chart `z`. -/
def tangentOfAt (hz : IsLieChart A s V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) (c : ι → C) :
    Over.mk t ⟶ A :=
  (existsUnique_tangentAt hz ht c).choose

lemma isInfinitesimal_tangentOfAt (hz : IsLieChart A s V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) (c : ι → C) :
    IsInfinitesimal (dualFst C) (tangentOfAt hz ht c) :=
  (existsUnique_tangentAt hz ht c).choose_spec.1.1

lemma snd_tangentCoords_tangentOfAt (hz : IsLieChart A s V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) (c : ι → C) (i : ι) :
    (tangentCoords z (tangentOfAt hz ht c) i).snd = c i :=
  (existsUnique_tangentAt hz ht c).choose_spec.1.2 i

/-- A tangent vector is the one with its coordinates. -/
lemma eq_tangentOfAt (hz : IsLieChart A s V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t)
    {y : Over.mk t ⟶ A} (hy : IsInfinitesimal (dualFst C) y) :
    y = tangentOfAt hz ht (fun i ↦ (tangentCoords z y i).snd) :=
  (existsUnique_tangentAt hz ht _).unique ⟨hy, fun _ ↦ rfl⟩
    ⟨isInfinitesimal_tangentOfAt hz ht _, snd_tangentCoords_tangentOfAt hz ht _⟩

omit [Fintype ι] in
/-- A sum of tangent vectors is a tangent vector. -/
lemma isInfinitesimal_dualFst_addAt {y x : Over.mk t ⟶ A}
    (hy : IsInfinitesimal (dualFst C) y) (hx : IsInfinitesimal (dualFst C) x) :
    IsInfinitesimal (dualFst C) (y + x) := by
  unfold IsInfinitesimal at hy hx ⊢
  rw [comp_add, hy, hx, add_zero]

lemma tangentOf_addAt (hz : IsLieChart A s V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) (c c' : ι → C) :
    tangentOfAt hz ht (c + c') = tangentOfAt hz ht c + tangentOfAt hz ht c' := by
  refine (existsUnique_tangentAt hz ht (c + c')).unique
    ⟨isInfinitesimal_tangentOfAt hz ht _, snd_tangentCoords_tangentOfAt hz ht _⟩
    ⟨isInfinitesimal_dualFst_addAt (isInfinitesimal_tangentOfAt hz ht c)
      (isInfinitesimal_tangentOfAt hz ht c'), fun i ↦ ?_⟩
  rw [hz.tangentCoords_add ht (isInfinitesimal_tangentOfAt hz ht c)
    (isInfinitesimal_tangentOfAt hz ht c'), Pi.add_apply, snd_add,
    snd_tangentCoords_tangentOfAt, snd_tangentCoords_tangentOfAt, Pi.add_apply]

omit [Fintype ι] [AddObj A] in
/-- The rescaling `ε ↦ a ε` of the dual numbers over `C`, for `a` in `C`, over the base. -/
def dualScaleAt (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) (a : C) :
    Over.mk t ⟶ Over.mk t :=
  Over.homMk (Spec.map (ofHom (epsScale C a))) (by
    change Spec.map _ ≫ t = t
    rw [← ht, ← Spec.map_comp_assoc, Category.assoc, ← CommRingCat.ofHom_comp,
      epsScale_comp_inlHom])

lemma tangentOf_smulAt (hz : IsLieChart A s V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) (a : C) (c : ι → C) :
    tangentOfAt hz ht (a • c) = dualScaleAt ht a ≫ tangentOfAt hz ht c := by
  have h_inf : IsInfinitesimal (dualFst C) (dualScaleAt ht a ≫ tangentOfAt hz ht c) :=
    IsInfinitesimal.precomp (isInfinitesimal_tangentOfAt hz ht c) (dualScaleAt ht a) rfl (𝟙 _) (by
      rw [Category.comp_id, ← CommRingCat.ofHom_comp, fstHom_comp_epsScale])
  refine (existsUnique_tangentAt hz ht (a • c)).unique
    ⟨isInfinitesimal_tangentOfAt hz ht _, snd_tangentCoords_tangentOfAt hz ht _⟩ ⟨h_inf, fun i ↦ ?_⟩
  have h := IsEtaleChart.tangentCoords_comp (z := z) (hz.zero_landsIn ht)
    (isInfinitesimal_tangentOfAt hz ht c) (dualScaleAt ht a) rfl
  rw [h]
  simp [epsScale, snd_tangentCoords_tangentOfAt]

variable {ι' : Type} [Fintype ι'] {V' : A.left.Opens} (z' : ι' → Γ(A.left, V'))
  {m' : O → Matrix ι' ι' B₀}

/-- The change of chart on tangent vectors over `C`: the coordinates in the chart `z'` of the
tangent vector with coordinates `c` in the chart `z`. -/
def chartChangeAt (hz : IsLieChart A s V z m)
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) (c : ι → C) : ι' → C :=
  fun j ↦ (tangentCoords z' (tangentOfAt hz ht c) j).snd

lemma chartChange_addAt (hz : IsLieChart A s V z m)
    (hz' : IsLieChart A s V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) (c c' : ι → C) :
    chartChangeAt z' hz ht (c + c') = chartChangeAt z' hz ht c + chartChangeAt z' hz ht c' := by
  funext j
  simp only [chartChangeAt, Pi.add_apply]
  rw [tangentOf_addAt, hz'.tangentCoords_add ht (isInfinitesimal_tangentOfAt hz ht c)
    (isInfinitesimal_tangentOfAt hz ht c'), Pi.add_apply, snd_add]

lemma chartChange_smulAt (hz : IsLieChart A s V z m)
    (hz' : IsLieChart A s V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) (a : C) (c : ι → C) :
    chartChangeAt z' hz ht (a • c) = a • chartChangeAt z' hz ht c := by
  funext j
  have h := IsEtaleChart.tangentCoords_comp (z := z') (hz'.zero_landsIn ht)
    (isInfinitesimal_tangentOfAt hz ht c) (dualScaleAt ht a) rfl
  simp only [chartChangeAt, Pi.smul_apply]
  rw [tangentOf_smulAt, h]
  simp [epsScale]

lemma chartChange_chartChangeAt (hz : IsLieChart A s V z m)
    (hz' : IsLieChart A s V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) (c : ι → C) :
    chartChangeAt z hz' ht (chartChangeAt z' hz ht c) = c := by
  have h : tangentOfAt hz ht c = tangentOfAt hz' ht (chartChangeAt z' hz ht c) :=
    eq_tangentOfAt hz' ht (isInfinitesimal_tangentOfAt hz ht c)
  funext i
  simp only [chartChangeAt]
  rw [← h]
  exact snd_tangentCoords_tangentOfAt hz ht c i

/-- **The change of chart is a `C`-linear isomorphism** of the coordinate spaces of two charts
at the origin over the same base point, for tangent vectors over any algebra `C` of the base ring. -/
def chartChangeEquivAt (hz : IsLieChart A s V z m)
    (hz' : IsLieChart A s V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) : (ι → C) ≃ₗ[C] (ι' → C) where
  toFun := chartChangeAt z' hz ht
  map_add' := chartChange_addAt z' hz hz' ht
  map_smul' := chartChange_smulAt z' hz hz' ht
  invFun := chartChangeAt z hz' ht
  left_inv := chartChange_chartChangeAt z' hz hz' ht
  right_inv := chartChange_chartChangeAt z hz' hz ht

/-! ### Base change of tangent vectors and the matrix of the change of chart -/

/-! ### The action in two charts -/

/-- **The change of chart carries the Lie matrices of the first chart to those of the second.** -/
theorem chartChangeAt_mulVec (hz : IsLieChart A s V z m) (hz' : IsLieChart A s V' z' m')
    (ht : Spec.map (φ ≫ ofHom (inlHom C C)) ≫ s = t) (a : O) (c : ι → C) :
    chartChangeAt z' hz ht (((m a).map φ.hom).mulVec c) =
      ((m' a).map φ.hom).mulVec (chartChangeAt z' hz ht c) := by
  -- `a • (the tangent vector with coordinates c)` has coordinates `m a c`
  have h_inf : IsInfinitesimal (dualFst C) (a • tangentOfAt hz ht c) :=
    (isInfinitesimal_tangentOfAt hz ht c).smul a
  have h_eq : tangentOfAt hz ht (((m a).map φ.hom).mulVec c) = a • tangentOfAt hz ht c := by
    refine (existsUnique_tangentAt hz ht _).unique
      ⟨isInfinitesimal_tangentOfAt hz ht _, snd_tangentCoords_tangentOfAt hz ht _⟩
      ⟨h_inf, fun i ↦ ?_⟩
    rw [hz.tangentCoords_smul ht (isInfinitesimal_tangentOfAt hz ht c) a]
    simp only [Matrix.mulVec, dotProduct, snd_sum, snd_mul, Matrix.map_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tangentCoords_eq_inr_sndAt hz ht (isInfinitesimal_tangentOfAt hz ht c) k,
      snd_tangentCoords_tangentOfAt]
    simp
  funext j
  simp only [chartChangeAt]
  rw [h_eq, hz'.tangentCoords_smul ht (isInfinitesimal_tangentOfAt hz ht c) a]
  simp only [Matrix.mulVec, dotProduct, snd_sum, snd_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tangentCoords_eq_inr_sndAt hz' ht (isInfinitesimal_tangentOfAt hz ht c) k]
  simp [chartChangeAt]

end New.Arakelov

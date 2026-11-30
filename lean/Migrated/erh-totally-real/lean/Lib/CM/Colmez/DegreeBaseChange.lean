import Lib.CM.Colmez.PeriodMetric
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.FieldTheory.PrimitiveElement

/-!
# The Arakelov degree of a lattice under extension of the number field

Let `K ⊆ K'` be number fields, `V` a `K`-vector space, `V'` a `K'`-vector space and
`β : V → V'` an additive map, semilinear for `K → K'`, that sends `K`-independent families to
`K'`-independent families (for instance `V = K^ι`, `V' = K'^ι`). For an `𝓞 K`-lattice `E` of
`V`, let `E' = 𝓞 K' · β(E)` (`extLattice`).

* `relIndex_extLattice_dvd`: for lattices `F ≤ E` of finite index, the index of `F'` in `E'`
  divides `[E : F] ^ [K' : K]`. (One generator at a time: for `E = F + 𝓞 K x` the two indices are
  the norms of the ideals `(F : x)` and `(F' : β x) ⊇ (F : x) 𝓞 K'`, and
  `N(I 𝓞 K') = N(I) ^ [K' : K]`, `absNorm_map_algebraMap`.)
* `deg_extLattice`: if `h`, `h'` are hermitian families on `V`, `V'` with
  `h'_{σ'}(β x, β y) = h_{σ'|K}(x, y)`, then `deg h' E' = deg h E` for every finitely generated
  `E`: for a free lattice the two degrees are equal term by term, and `E` lies between two free
  lattices, so the divisibility above, applied twice, gives the equality.
-/

noncomputable section

namespace New.Arakelov

open NumberField Module

variable {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

/-- **The norm of an extended ideal**: `N(I 𝓞 K') = N(I) ^ [K' : K]`. -/
theorem absNorm_map_algebraMap (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 K) (𝓞 K'))) = Ideal.absNorm I ^ finrank K K' := by
  rw [← Ideal.absNorm_relNorm (𝓞 K), Ideal.relNorm_algebraMap, map_pow,
    IsFractionRing.finrank_eq (𝓞 K) K (𝓞 K') K']

/-- The norm of an ideal is its index as an additive subgroup. -/
lemma absNorm_eq_index (I : Ideal (𝓞 K)) : Ideal.absNorm I = I.toAddSubgroup.index :=
  Ideal.absNorm_apply I

/-- The number of embeddings of `K'` above an embedding of `K` is `[K' : K]`: a sum over the
embeddings of `K'` of a function of the restriction to `K`. -/
lemma sum_comp_algebraMap (f : (K →+* ℂ) → ℝ) :
    ∑ σ' : K' →+* ℂ, f (σ'.comp (algebraMap K K')) = finrank K K' * ∑ σ : K →+* ℂ, f σ := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ (fun σ' : K' →+* ℂ ↦ σ'.comp (algebraMap K K')) f,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 2
  -- the embeddings of `K'` above `σ` are the `K`-algebra maps `K' → ℂ`
  let : Algebra K ℂ := σ.toAlgebra
  have h_card := AlgHom.card (F := K) (E := K') ℂ
  rw [← h_card, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun s ↦ { s.1 with commutes' := fun x ↦ RingHom.congr_fun s.2 x }
      invFun := fun a ↦ ⟨a.toRingHom, RingHom.ext fun x ↦ a.commutes x⟩
      left_inv := fun s ↦ rfl
      right_inv := fun a ↦ rfl }

section Lattice

variable {V V' : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [AddCommGroup V'] [Module K' V'] [Module (𝓞 K') V'] [IsScalarTower (𝓞 K') K' V']
  (β : V →+ V')

/-- The extension to `𝓞 K'` of an `𝓞 K`-lattice: the `𝓞 K'`-span of its image. -/
def extLattice (E : Submodule (𝓞 K) V) : Submodule (𝓞 K') V' :=
  Submodule.span (𝓞 K') (β '' E)

omit [NumberField K] [NumberField K'] [Algebra K K'] [Module K V] [IsScalarTower (𝓞 K) K V]
  [Module K' V'] [IsScalarTower (𝓞 K') K' V'] in
lemma extLattice_mono {F E : Submodule (𝓞 K) V} (h : F ≤ E) :
    extLattice (K' := K') β F ≤ extLattice β E :=
  Submodule.span_mono (Set.image_mono h)

variable {β}

omit [NumberField K] [NumberField K'] [Module K V] [IsScalarTower (𝓞 K) K V] [Module K' V']
  [IsScalarTower (𝓞 K') K' V'] in
lemma extLattice_sup_span_singleton
    (hβ : ∀ (a : 𝓞 K) (x : V), β (a • x) = algebraMap (𝓞 K) (𝓞 K') a • β x)
    (F : Submodule (𝓞 K) V) (x : V) :
    extLattice (K' := K') β (F ⊔ Submodule.span (𝓞 K) {x}) =
      extLattice β F ⊔ Submodule.span (𝓞 K') {β x} := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨f, hf, c, hc, rfl⟩ := Submodule.mem_sup.1 he
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hc
    rw [map_add, hβ]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.subset_span ⟨f, hf, rfl⟩))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  · refine sup_le (extLattice_mono β le_sup_left) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span
      ⟨x, Submodule.mem_sup_right (Submodule.mem_span_singleton_self x), rfl⟩

/-- The index of `F` in `F + R x` is the index of the ideal `(F : x)`. -/
lemma relIndex_sup_span_singleton {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (F : Submodule R M) (x : M) :
    F.toAddSubgroup.relIndex (F ⊔ Submodule.span R {x}).toAddSubgroup =
      (F.comap (LinearMap.toSpanSingleton R M x)).toAddSubgroup.index := by
  have h_range : (Submodule.span R {x}).toAddSubgroup =
      AddSubgroup.map (LinearMap.toSpanSingleton R M x).toAddMonoidHom ⊤ := by
    ext y
    simp only [Submodule.mem_toAddSubgroup, Submodule.mem_span_singleton, AddSubgroup.mem_map,
      AddSubgroup.mem_top, true_and]
    rfl
  rw [Submodule.sup_toAddSubgroup, sup_comm, AddSubgroup.relIndex_sup_right, h_range,
    ← AddSubgroup.relIndex_comap, AddSubgroup.relIndex_top_right]
  rfl

omit [Module K V] [IsScalarTower (𝓞 K) K V] [Module K' V'] [IsScalarTower (𝓞 K') K' V'] in
/-- **One generator.** The index of `F'` in `(F + 𝓞 K x)'` divides
`[F + 𝓞 K x : F] ^ [K' : K]`. -/
lemma relIndex_extLattice_sup_span_singleton_dvd
    (hβ : ∀ (a : 𝓞 K) (x : V), β (a • x) = algebraMap (𝓞 K) (𝓞 K') a • β x)
    (F : Submodule (𝓞 K) V) (x : V) :
    (extLattice (K' := K') β F).toAddSubgroup.relIndex
        (extLattice (K' := K') β (F ⊔ Submodule.span (𝓞 K) {x})).toAddSubgroup ∣
      F.toAddSubgroup.relIndex (F ⊔ Submodule.span (𝓞 K) {x}).toAddSubgroup ^ finrank K K' := by
  rw [extLattice_sup_span_singleton hβ, relIndex_sup_span_singleton,
    relIndex_sup_span_singleton, ← absNorm_eq_index, ← absNorm_eq_index,
    ← absNorm_map_algebraMap (K' := K')]
  refine Ideal.absNorm_dvd_absNorm_of_le (Ideal.map_le_iff_le_comap.2 fun a ha ↦ ?_)
  change algebraMap (𝓞 K) (𝓞 K') a • β x ∈ extLattice β F
  rw [← hβ]
  exact Submodule.subset_span ⟨a • x, ha, rfl⟩

omit [Module K V] [IsScalarTower (𝓞 K) K V] [Module K' V'] [IsScalarTower (𝓞 K') K' V'] in
/-- **The index of extended lattices.** For `𝓞 K`-lattices `F ≤ E` of finite index, the index
of `F'` in `E'` divides `[E : F] ^ [K' : K]`. -/
theorem relIndex_extLattice_dvd
    (hβ : ∀ (a : 𝓞 K) (x : V), β (a • x) = algebraMap (𝓞 K) (𝓞 K') a • β x) :
    ∀ (m : ℕ) (F E : Submodule (𝓞 K) V), F ≤ E → F.toAddSubgroup.relIndex E.toAddSubgroup = m →
      m ≠ 0 → (extLattice (K' := K') β F).toAddSubgroup.relIndex
        (extLattice (K' := K') β E).toAddSubgroup ∣ m ^ finrank K K' := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro F E hFE hm hm0
    by_cases hEF : E ≤ F
    · have : E = F := le_antisymm hEF hFE
      subst this
      rw [AddSubgroup.relIndex_self]
      exact one_dvd _
    · obtain ⟨x, hxE, hxF⟩ := IsConcreteLE.not_le_iff_exists.1 hEF
      set E₁ := F ⊔ Submodule.span (𝓞 K) {x} with hE₁
      have hFE₁ : F ≤ E₁ := le_sup_left
      have hE₁E : E₁ ≤ E := sup_le hFE ((Submodule.span_singleton_le_iff_mem x E).2 hxE)
      have h_mul := AddSubgroup.relIndex_mul_relIndex (H := F.toAddSubgroup)
        (K := E₁.toAddSubgroup) (L := E.toAddSubgroup) (fun y hy ↦ hFE₁ hy) (fun y hy ↦ hE₁E hy)
      rw [hm] at h_mul
      have ha0 : F.toAddSubgroup.relIndex E₁.toAddSubgroup ≠ 0 := fun h0 ↦ by
        rw [h0, zero_mul] at h_mul
        exact hm0 h_mul.symm
      have hb0 : E₁.toAddSubgroup.relIndex E.toAddSubgroup ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at h_mul
        exact hm0 h_mul.symm
      have ha1 : F.toAddSubgroup.relIndex E₁.toAddSubgroup ≠ 1 := fun h1 ↦ by
        have hle : E₁.toAddSubgroup ≤ F.toAddSubgroup := AddSubgroup.relIndex_eq_one.1 h1
        exact hxF (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)))
      have hb_lt : E₁.toAddSubgroup.relIndex E.toAddSubgroup < m := by
        have h2 : 2 ≤ F.toAddSubgroup.relIndex E₁.toAddSubgroup := by omega
        have hb_pos : 0 < E₁.toAddSubgroup.relIndex E.toAddSubgroup := Nat.pos_of_ne_zero hb0
        nlinarith
      have h_ih := ih _ hb_lt E₁ E hE₁E rfl hb0
      have h_cyc := relIndex_extLattice_sup_span_singleton_dvd (K' := K') hβ F x
      have h_mul' := AddSubgroup.relIndex_mul_relIndex
        (H := (extLattice (K' := K') β F).toAddSubgroup)
        (K := (extLattice (K' := K') β E₁).toAddSubgroup)
        (L := (extLattice (K' := K') β E).toAddSubgroup)
        (fun y hy ↦ extLattice_mono β hFE₁ hy) (fun y hy ↦ extLattice_mono β hE₁E hy)
      rw [← h_mul', ← h_mul, mul_pow]
      exact mul_dvd_mul h_cyc h_ih

/-! ### Frames and Gram determinants -/

variable (hβK : ∀ (a : K) (x : V), β (a • x) = algebraMap K K' a • β x)

include hβK

omit [NumberField K] [NumberField K'] in
/-- A `K → K'`-semilinear map is `𝓞 K → 𝓞 K'`-semilinear. -/
lemma map_integer_smul (a : 𝓞 K) (x : V) : β (a • x) = algebraMap (𝓞 K) (𝓞 K') a • β x := by
  rw [← IsScalarTower.algebraMap_smul K a x, hβK,
    ← IsScalarTower.algebraMap_smul K' (algebraMap (𝓞 K) (𝓞 K') a) (β x)]
  rfl

omit [NumberField K] [NumberField K'] in
/-- The extension of the lattice spanned by a set is spanned by its image. -/
lemma extLattice_span (S : Set V) :
    extLattice (K' := K') β (Submodule.span (𝓞 K) S) = Submodule.span (𝓞 K') (β '' S) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨e, he, rfl⟩
    induction he using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [map_integer_smul hβK]; exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

omit [NumberField K] [NumberField K'] in
lemma extLattice_fg {E : Submodule (𝓞 K) V} (hE : E.FG) : (extLattice (K' := K') β E).FG := by
  obtain ⟨S, rfl⟩ := hE
  rw [extLattice_span hβK]
  exact Submodule.fg_span (S.finite_toSet.image β)

omit [NumberField K] [NumberField K'] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Module (𝓞 K') V'] [IsScalarTower (𝓞 K') K' V'] in
/-- The image of the `K`-span of a set lies in the `K'`-span of its image. -/
lemma map_mem_span {S : Set V} {x : V} (hx : x ∈ Submodule.span K S) :
    β x ∈ Submodule.span K' (β '' S) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [hβK]; exact Submodule.smul_mem _ _ hx

omit [NumberField K] [NumberField K'] [IsScalarTower (𝓞 K) K V] in
/-- If `E` lies in the `K`-span of `F`, then `E'` lies in the `K'`-span of `F'`. -/
lemma extLattice_subset_span {F E : Submodule (𝓞 K) V}
    (h : (E : Set V) ⊆ Submodule.span K (F : Set V)) :
    (extLattice (K' := K') β E : Set V') ⊆
      Submodule.span K' (extLattice (K' := K') β F : Set V') := by
  have h_le : extLattice (K' := K') β E ≤
      (Submodule.span K' (extLattice (K' := K') β F : Set V')).restrictScalars (𝓞 K') := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨e, he, rfl⟩
    exact Submodule.span_mono (fun y hy ↦ Submodule.subset_span hy) (map_mem_span hβK (h he))
  exact fun y hy ↦ h_le hy

omit [NumberField K] [NumberField K'] [IsScalarTower (𝓞 K) K V] in
/-- The image of a frame of `E` is a frame of `E'`, if it is `K'`-independent. -/
lemma IsFrame.extLattice {E : Submodule (𝓞 K) V} {r : ℕ} {v : Fin r → V} (hv : IsFrame K E v)
    (hind : LinearIndependent K' (β ∘ v)) : IsFrame K' (extLattice (K' := K') β E) (β ∘ v) := by
  refine ⟨fun i ↦ Submodule.subset_span ⟨v i, hv.1 i, rfl⟩, hind, ?_⟩
  have h_le : New.Arakelov.extLattice (K' := K') β E ≤
      (Submodule.span K' (Set.range (β ∘ v))).restrictScalars (𝓞 K') := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨e, he, rfl⟩
    have := map_mem_span hβK (hv.2.2 he)
    rwa [← Set.range_comp] at this
  exact fun y hy ↦ h_le hy

omit hβK [NumberField K] [NumberField K'] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Module (𝓞 K') V'] [IsScalarTower (𝓞 K') K' V'] in
/-- The Gram matrix of the image of a family. -/
lemma gram_comp {h : HermFam K V} {h' : HermFam K' V'}
    (hh : ∀ (σ' : K' →+* ℂ) (x y : V),
      h'.form σ' (β x) (β y) = h.form (σ'.comp (algebraMap K K')) x y)
    (σ' : K' →+* ℂ) {r : ℕ} (v : Fin r → V) :
    h'.gram σ' (β ∘ v) = h.gram (σ'.comp (algebraMap K K')) v := by
  ext i j
  exact hh σ' (v i) (v j)

/-- **Free lattices.** For a `K`-independent family `v` with `K'`-independent image, the
lattice spanned by `v` and its extension have the same degree. -/
lemma deg_extLattice_span {h : HermFam K V} {h' : HermFam K' V'}
    (hh : ∀ (σ' : K' →+* ℂ) (x y : V),
      h'.form σ' (β x) (β y) = h.form (σ'.comp (algebraMap K K')) x y)
    {r : ℕ} {v : Fin r → V} (hv : LinearIndependent K v)
    (hind : LinearIndependent K' (β ∘ v)) :
    deg h' (extLattice (K' := K') β (Submodule.span (𝓞 K) (Set.range v))) =
      deg h (Submodule.span (𝓞 K) (Set.range v)) := by
  have hF : IsFrame K (Submodule.span (𝓞 K) (Set.range v)) v :=
    ⟨fun i ↦ Submodule.subset_span ⟨i, rfl⟩, hv,
      Submodule.span_le_restrictScalars (𝓞 K) K (Set.range v)⟩
  have hF' := hF.extLattice hβK hind
  rw [arakelovDegree_eq_degreeOfFamily h' (extLattice_fg hβK (Submodule.fg_span (Set.finite_range v))) hF',
    arakelovDegree_eq_degreeOfFamily h (Submodule.fg_span (Set.finite_range v)) hF]
  unfold degreeOfFamily
  have h_span : Submodule.span (𝓞 K') (Set.range (β ∘ v)) =
      extLattice (K' := K') β (Submodule.span (𝓞 K) (Set.range v)) := by
    rw [extLattice_span hβK, Set.range_comp]
  have h_sum : ∑ σ' : K' →+* ℂ, Real.log (h'.gram σ' (β ∘ v)).det.re =
      finrank K K' * ∑ σ : K →+* ℂ, Real.log (h.gram σ v).det.re := by
    rw [← sum_comp_algebraMap (K' := K') fun σ ↦ Real.log (h.gram σ v).det.re]
    exact Finset.sum_congr rfl fun σ' _ ↦ by rw [gram_comp hh]
  have h_fin : (finrank ℚ K' : ℝ) = finrank K K' * finrank ℚ K := by
    rw [← Nat.cast_mul, mul_comm, Module.finrank_mul_finrank ℚ K K']
  have hn : (finrank K K' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have hK : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [h_span, AddSubgroup.relIndex_self, AddSubgroup.relIndex_self, h_sum, h_fin]
  simp only [Nat.cast_one, Real.log_one, zero_sub]
  field_simp

/-- **Comparison of two lattices.** For finitely generated `F ≤ E` with `E` in the `K`-span of
`F`: `deg E' - deg F' ≤ deg E - deg F`. -/
lemma deg_extLattice_sub_le (h : HermFam K V) (h' : HermFam K' V') {F E : Submodule (𝓞 K) V}
    (hF : F.FG) (hE : E.FG) (hle : F ≤ E) (hspan : (E : Set V) ⊆ Submodule.span K (F : Set V)) :
    deg h' (extLattice (K' := K') β E) - deg h' (extLattice (K' := K') β F) ≤
      deg h E - deg h F := by
  have h1 := deg_of_le h hF hE hle hspan
  have h2 := deg_of_le h' (extLattice_fg hβK hF) (extLattice_fg hβK hE) (extLattice_mono β hle)
    (extLattice_subset_span hβK hspan)
  -- the index of `F` in `E` is finite
  obtain ⟨v, hv⟩ := exists_isFrame F hF
  have hvE : IsFrame K E v :=
    ⟨fun i ↦ hle (hv.1 i), hv.2.1, fun x hx ↦ by
      have := hspan hx
      rwa [← hv.ds_spanK_eq] at this⟩
  have h_idx : F.toAddSubgroup.relIndex E.toAddSubgroup ≠ 0 := fun h0 ↦ by
    have hS : Submodule.span (𝓞 K) (Set.range v) ≤ F :=
      Submodule.span_le.2 (Set.range_subset_iff.2 hv.1)
    have hd := AddSubgroup.relIndex_dvd_of_le_left E.toAddSubgroup
      (show (Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup ≤ F.toAddSubgroup from
        fun x hx ↦ hS hx)
    rw [h0, zero_dvd_iff] at hd
    exact hvE.relIndex_ne_zero hE hd
  have h_dvd := relIndex_extLattice_dvd (K' := K') (map_integer_smul hβK) _ F E hle rfl h_idx
  have h_pow : F.toAddSubgroup.relIndex E.toAddSubgroup ^ finrank K K' ≠ 0 := pow_ne_zero _ h_idx
  have h_le : (extLattice (K' := K') β F).toAddSubgroup.relIndex
      (extLattice (K' := K') β E).toAddSubgroup ≤
        F.toAddSubgroup.relIndex E.toAddSubgroup ^ finrank K K' :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero h_pow) h_dvd
  have h_pos : 0 < (extLattice (K' := K') β F).toAddSubgroup.relIndex
      (extLattice (K' := K') β E).toAddSubgroup :=
    Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_dvd_iff] at h_dvd
      exact h_pow h_dvd
  have h_log : Real.log ((extLattice (K' := K') β F).toAddSubgroup.relIndex
      (extLattice (K' := K') β E).toAddSubgroup : ℝ) ≤
        finrank K K' * Real.log (F.toAddSubgroup.relIndex E.toAddSubgroup : ℝ) := by
    rw [← Real.log_pow, ← Nat.cast_pow]
    exact Real.log_le_log (Nat.cast_pos.2 h_pos) (Nat.cast_le.2 h_le)
  have h_fin : (finrank ℚ K' : ℝ) = finrank K K' * finrank ℚ K := by
    rw [← Nat.cast_mul, mul_comm, Module.finrank_mul_finrank ℚ K K']
  have hn : (0 : ℝ) < finrank K K' := Nat.cast_pos.2 Module.finrank_pos
  have hK : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  rw [h1, h2, h_fin]
  have h_div : Real.log ((extLattice (K' := K') β F).toAddSubgroup.relIndex
      (extLattice (K' := K') β E).toAddSubgroup : ℝ) / (finrank K K' * finrank ℚ K) ≤
        Real.log (F.toAddSubgroup.relIndex E.toAddSubgroup : ℝ) / finrank ℚ K := by
    rw [div_le_div_iff₀ (mul_pos hn hK) hK]
    nlinarith [mul_le_mul_of_nonneg_right h_log hK.le]
  linarith

/-- **The Arakelov degree is invariant under extension of the number field.** If the hermitian
families satisfy `h'_{σ'}(β x, β y) = h_{σ'|K}(x, y)` and `β` sends `K`-independent families to
`K'`-independent families, then `deg h' (𝓞 K' · β E) = deg h E` for every finitely generated
`𝓞 K`-lattice `E`. -/
theorem deg_extLattice {h : HermFam K V} {h' : HermFam K' V'}
    (hh : ∀ (σ' : K' →+* ℂ) (x y : V),
      h'.form σ' (β x) (β y) = h.form (σ'.comp (algebraMap K K')) x y)
    (hind : ∀ {r : ℕ} (v : Fin r → V), LinearIndependent K v → LinearIndependent K' (β ∘ v))
    {E : Submodule (𝓞 K) V} (hE : E.FG) : deg h' (extLattice (K' := K') β E) = deg h E := by
  obtain ⟨v, hv⟩ := exists_isFrame E hE
  -- the free lattice `F` spanned by the frame, inside `E`
  have hFE : Submodule.span (𝓞 K) (Set.range v) ≤ E := Submodule.span_le.2 (Set.range_subset_iff.2 hv.1)
  have hF_fg : (Submodule.span (𝓞 K) (Set.range v)).FG := Submodule.fg_span (Set.finite_range v)
  have hEF : (E : Set V) ⊆
      Submodule.span K (Submodule.span (𝓞 K) (Set.range v) : Set V) := fun x hx ↦
    Submodule.span_mono Submodule.subset_span (hv.2.2 hx)
  have h_low := deg_extLattice_sub_le hβK h h' hF_fg hE hFE hEF
  rw [deg_extLattice_span hβK hh hv.2.1 (hind v hv.2.1)] at h_low
  -- the free lattice `G = m⁻¹ F` containing `E`, `m` the index of `F` in `E`
  set m := (Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.relIndex E.toAddSubgroup with hm
  have hm0 : m ≠ 0 := hv.relIndex_ne_zero hE
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm0
  let w : Fin (latRank K E) → V := fun i ↦ (m : K)⁻¹ • v i
  have hw : LinearIndependent K w :=
    hv.2.1.units_smul fun _ ↦ (Units.mk0 (m : K)⁻¹ (inv_ne_zero hmK))
  have hG_fg : (Submodule.span (𝓞 K) (Set.range w)).FG := Submodule.fg_span (Set.finite_range w)
  have hEG : E ≤ Submodule.span (𝓞 K) (Set.range w) := fun x hx ↦ by
    have h_mem : m • x ∈ Submodule.span (𝓞 K) (Set.range v) :=
      AddSubgroup.nsmul_relIndex_mem (Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 K)).1 h_mem
    have hx_eq : x = ∑ i, c i • w i := by
      have h1 : (m : K)⁻¹ • (m • x) = x := by
        rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hmK, one_smul]
      rw [← h1, ← hc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hGE : (Submodule.span (𝓞 K) (Set.range w) : Set V) ⊆ Submodule.span K (E : Set V) := by
    have h_le : Submodule.span (𝓞 K) (Set.range w) ≤
        (Submodule.span K (E : Set V)).restrictScalars (𝓞 K) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (hv.1 i))
    exact fun y hy ↦ h_le hy
  have h_up := deg_extLattice_sub_le hβK h h' hE hG_fg hEG hGE
  rw [deg_extLattice_span hβK hh hw (hind w hw)] at h_up
  linarith

end Lattice

/-! ### Coordinate spaces and period metrics -/

section Coordinates

variable (K K') (ι : Type*)

/-- The map `K^ι → K'^ι` induced by `K → K'`. -/
def coordMap : (ι → K) →+ (ι → K') := (algebraMap K K').toAddMonoidHom.compLeft ι

variable {K K' ι}

omit [NumberField K] [NumberField K'] in
@[simp] lemma coordMap_apply (x : ι → K) : coordMap K K' ι x = algebraMap K K' ∘ x := rfl

omit [NumberField K] [NumberField K'] in
lemma coordMap_smul (a : K) (x : ι → K) :
    coordMap K K' ι (a • x) = algebraMap K K' a • coordMap K K' ι x := by
  funext i
  simp

omit [NumberField K] [NumberField K'] in
lemma linearIndependent_coordMap [Fintype ι] {r : ℕ} (v : Fin r → ι → K)
    (hv : LinearIndependent K v) : LinearIndependent K' (coordMap K K' ι ∘ v) :=
  linearIndependent_algebraMap_comp_iff.2 hv

/-- **The degree for a period family is invariant under extension of the number field.** For
period matrices `P σ` and scalars `κ σ` indexed by the embeddings of `K`, the `𝓞 K'`-span of a
finitely generated `𝓞 K`-lattice `E` of `K^ι` has, for the family `σ' ↦ (P (σ'|K), κ (σ'|K))`,
the degree of `E`. -/
theorem deg_ofPeriods_extLattice [Fintype ι] [DecidableEq ι] (P : (K →+* ℂ) → Matrix ι ι ℂ)
    (hP : ∀ σ, (P σ).det ≠ 0) (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ)
    {E : Submodule (𝓞 K) (ι → K)} (hE : E.FG) :
    deg (HermFam.ofPeriods (fun σ' : K' →+* ℂ ↦ P (σ'.comp (algebraMap K K')))
        (fun _ ↦ hP _) (fun σ' ↦ κ (σ'.comp (algebraMap K K'))) (fun _ ↦ hκ _))
      (extLattice (K' := K') (coordMap K K' ι) E) = deg (HermFam.ofPeriods P hP κ hκ) E :=
  deg_extLattice coordMap_smul (fun _ _ _ ↦ rfl) linearIndependent_coordMap hE

end Coordinates

end New.Arakelov

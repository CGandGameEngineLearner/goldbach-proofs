import Lib.CM.Colmez.PeriodMetric

/-!
# Transport of the Arakelov degree along a linear isomorphism

The normalised Arakelov degree of a hermitian lattice (`New.Arakelov.deg`) is invariant under a
`K`-linear isomorphism that carries the lattice and the forms: for `f : V ≃ₗ[K] V'`, a family
`h` of hermitian forms on `V'` and a finitely generated `𝓞 K`-submodule `E` of `V`,
`deg (h.comap f) E = deg h (f E)` (`deg_comap_equiv`).

This is what makes the Faltings height computed in a chart (`New.Arakelov.IsFaltingsHeight`)
independent of the chart: two charts of étale coordinates at the origin differ on tangent vectors
by an invertible matrix over `K`, which carries the Lie lattice of one chart to that of the
other and the period metric of one to that of the other.
-/

noncomputable section

namespace New.Arakelov

open NumberField Module Matrix

variable {K : Type*} [Field K] {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V']

/-- The pull-back of a family of hermitian forms along an injective `K`-linear map. -/
def HermFam.comap (h : HermFam K V') (f : V →ₗ[K] V') (hf : Function.Injective f) :
    HermFam K V where
  form σ x y := h.form σ (f x) (f y)
  add_right σ x y z := by rw [map_add, h.add_right]
  smul_right σ a x y := by rw [map_smul, h.smul_right]
  conj_symm σ x y := h.conj_symm σ (f x) (f y)
  posDef σ n v hv := h.posDef σ n (f ∘ v) (hv.map' f (LinearMap.ker_eq_bot.2 hf))

lemma HermFam.comap_gram (h : HermFam K V') (f : V →ₗ[K] V') (hf : Function.Injective f)
    (σ : K →+* ℂ) {n : ℕ} (v : Fin n → V) : (h.comap f hf).gram σ v = h.gram σ (f ∘ v) := rfl

variable [NumberField K] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Module (𝓞 K) V']
  [IsScalarTower (𝓞 K) K V']

omit [NumberField K] in
/-- The image under a `K`-linear isomorphism of a frame of a lattice is a frame of the image
lattice. -/
lemma IsFrame.map_equiv {E : Submodule (𝓞 K) V} {r : ℕ} {v : Fin r → V} (hv : IsFrame K E v)
    (f : V ≃ₗ[K] V') :
    IsFrame K (E.map ((f : V →ₗ[K] V').restrictScalars (𝓞 K))) (f ∘ v) := by
  refine ⟨fun i ↦ ⟨v i, hv.1 i, rfl⟩, hv.2.1.map' (f : V →ₗ[K] V') f.ker, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ Submodule.span K (Set.range v) := hv.2.2 hx
  have h_img : (f : V →ₗ[K] V') x ∈ Submodule.map (f : V →ₗ[K] V') (Submodule.span K (Set.range v)) :=
    Submodule.mem_map_of_mem hx'
  rw [Submodule.map_span, ← Set.range_comp] at h_img
  exact h_img

/-- **The Arakelov degree is invariant under transport by a linear isomorphism.** -/
theorem deg_comap_equiv (h : HermFam K V') (f : V ≃ₗ[K] V') {E : Submodule (𝓞 K) V}
    (hE : E.FG) :
    deg (h.comap (f : V →ₗ[K] V') f.injective) E =
      deg h (E.map ((f : V →ₗ[K] V').restrictScalars (𝓞 K))) := by
  obtain ⟨v, hv⟩ := exists_isFrame E hE
  have hv' := hv.map_equiv f
  rw [arakelovDegree_eq_degreeOfFamily _ hE hv,
    arakelovDegree_eq_degreeOfFamily h (hE.map _) hv']
  unfold degreeOfFamily
  have h_idx : (Submodule.span (𝓞 K) (Set.range (f ∘ v))).toAddSubgroup.relIndex
      (E.map ((f : V →ₗ[K] V').restrictScalars (𝓞 K))).toAddSubgroup =
      (Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.relIndex E.toAddSubgroup := by
    have h_span : Submodule.span (𝓞 K) (Set.range (f ∘ v)) =
        (Submodule.span (𝓞 K) (Set.range v)).map ((f : V →ₗ[K] V').restrictScalars (𝓞 K)) := by
      rw [Submodule.map_span, Set.range_comp]
      rfl
    rw [h_span, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ f.injective
  rw [h_idx]
  rfl

/-- Two families with the same forms are equal. -/
lemma HermFam.ext_form {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {h h' : HermFam K V} (hf : h.form = h'.form) : h = h' := by
  cases h
  cases h'
  simp only [HermFam.mk.injEq]
  exact hf

/-- **Change of chart for the period metric.** For a `K`-linear automorphism `f` of `ι → K` with
matrix `G`, the period family with matrices `P σ * σ(G)` is the pull-back along `f` of the
period family with matrices `P σ`; hence its degree on a lattice `E` is the degree of the latter
on `f E`. (If `z' = f ∘ z` on tangent vectors, the Lie lattice in the chart `z'` is `f` of the
Lie lattice in the chart `z`, and the period matrices are `P' σ = P σ * σ(G)⁻¹`.) -/
theorem deg_ofPeriods_mul_map {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) (f : (ι → K) ≃ₗ[K] (ι → K))
    (hP' : ∀ σ, (P σ * (LinearMap.toMatrix' (f : (ι → K) →ₗ[K] (ι → K))).map σ).det ≠ 0)
    {E : Submodule (𝓞 K) (ι → K)} (hE : E.FG) :
    deg (HermFam.ofPeriods
        (fun σ ↦ P σ * (LinearMap.toMatrix' (f : (ι → K) →ₗ[K] (ι → K))).map σ) hP' κ hκ) E =
      deg (HermFam.ofPeriods P hP κ hκ)
        (E.map ((f : (ι → K) →ₗ[K] (ι → K)).restrictScalars (𝓞 K))) := by
  rw [← deg_comap_equiv (HermFam.ofPeriods P hP κ hκ) f hE]
  congr 1
  refine HermFam.ext_form ?_
  funext σ x y
  have h_comp (x : ι → K) : (σ ∘ (f x) : ι → ℂ) =
      (LinearMap.toMatrix' (f : (ι → K) →ₗ[K] (ι → K))).map σ *ᵥ (σ ∘ x) := by
    ext i
    have h1 : f x = LinearMap.toMatrix' (f : (ι → K) →ₗ[K] (ι → K)) *ᵥ x :=
      (LinearMap.toMatrix'_mulVec _ x).symm
    rw [Function.comp_apply, h1]
    exact RingHom.map_mulVec σ _ x i
  change _ = (κ σ : ℂ) * (star (P σ *ᵥ (σ ∘ (f x))) ⬝ᵥ (P σ *ᵥ (σ ∘ (f y))))
  rw [h_comp x, h_comp y, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl

/-! ### The degree for a period family depends only on `κ ^ g * |det P|²` -/

/-- The degree of a lattice depends on the family of hermitian forms only through the Gram
determinants of the frames of the lattice. -/
lemma deg_congr_det {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V]
    [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h h' : HermFam K V)
    (E : Submodule (𝓞 K) V)
    (hdet : ∀ (σ : K →+* ℂ) {r : ℕ} (v : Fin r → V), IsFrame K E v →
      (h.gram σ v).det = (h'.gram σ v).det) : deg h E = deg h' E := by
  unfold deg
  split_ifs with hE
  · unfold degreeOfFamily
    simp only [hdet _ _ hE.choose_spec]
  · rfl

section GramDet

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gram determinant of a period family on `#ι` vectors: `κ ^ g * |det P|² * |det σ(v)|²`,
the matrix `σ(v)` being made square by a bijection `e : Fin n ≃ ι`. -/
lemma gram_det_ofPeriods (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) (σ : K →+* ℂ) {n : ℕ} (v : Fin n → ι → K)
    (e : Fin n ≃ ι) :
    ((HermFam.ofPeriods P hP κ hκ).gram σ v).det =
      (κ σ : ℂ) ^ Fintype.card ι * (star (P σ).det * (P σ).det) *
        (star ((embMatrix σ v).submatrix id e.symm).det *
          ((embMatrix σ v).submatrix id e.symm).det) := by
  rw [HermFam.ofPeriods_gram]
  have hκ1 : (κ σ • (1 : Matrix ι ι ℂ)) = (κ σ : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j
    simp
  have h_sq : (P σ * embMatrix σ v)ᴴ * (κ σ • (1 : Matrix ι ι ℂ)) * (P σ * embMatrix σ v) =
      ((P σ * (embMatrix σ v).submatrix id e.symm)ᴴ * ((κ σ : ℂ) • (1 : Matrix ι ι ℂ)) *
        (P σ * (embMatrix σ v).submatrix id e.symm)).submatrix e e := by
    rw [hκ1]
    have h1 : (P σ * (embMatrix σ v).submatrix id e.symm).submatrix id e =
        P σ * embMatrix σ v := by
      rw [← Matrix.submatrix_mul_equiv (P σ) ((embMatrix σ v).submatrix id e.symm) id
        (Equiv.refl ι) e]
      simp [Matrix.submatrix_submatrix]
    rw [← h1]
    symm
    rw [← Matrix.submatrix_mul_equiv _ _ e (Equiv.refl ι) e,
      ← Matrix.submatrix_mul_equiv _ _ e (Equiv.refl ι) (Equiv.refl ι)]
    simp [Matrix.conjTranspose_submatrix]
  rw [h_sq, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, Matrix.det_mul, Matrix.det_smul, Matrix.det_one, star_mul']
  ring

/-- **The degree for a period family depends only on `κ ^ g * |det P|²`.** If two systems of
period matrices and scalars have the same `κ σ ^ g * |det (P σ)|²` at every embedding, they give
the same degree to every lattice all of whose frames have `g = #ι` vectors (a lattice of full
rank in `ι → K`). -/
theorem deg_ofPeriods_eq_of_det [NumberField K] {P P' : (K →+* ℂ) → Matrix ι ι ℂ}
    (hP : ∀ σ, (P σ).det ≠ 0) (hP' : ∀ σ, (P' σ).det ≠ 0) {κ κ' : (K →+* ℂ) → ℝ}
    (hκ : ∀ σ, 0 < κ σ) (hκ' : ∀ σ, 0 < κ' σ)
    (hdet : ∀ σ, (κ σ : ℂ) ^ Fintype.card ι * (star (P σ).det * (P σ).det) =
      (κ' σ : ℂ) ^ Fintype.card ι * (star (P' σ).det * (P' σ).det))
    (E : Submodule (𝓞 K) (ι → K))
    (hfull : ∀ {r : ℕ} (v : Fin r → ι → K), IsFrame K E v → r = Fintype.card ι) :
    deg (HermFam.ofPeriods P hP κ hκ) E = deg (HermFam.ofPeriods P' hP' κ' hκ') E := by
  refine deg_congr_det _ _ E fun σ r v hv ↦ ?_
  have hr : r = Fintype.card ι := hfull v hv
  let e : Fin r ≃ ι := (finCongr hr).trans (Fintype.equivFin ι).symm
  rw [gram_det_ofPeriods P hP κ hκ σ v e, gram_det_ofPeriods P' hP' κ' hκ' σ v e, hdet σ]

end GramDet

end New.Arakelov

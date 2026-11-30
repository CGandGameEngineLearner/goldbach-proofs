import Lib.CM.Colmez.FaltingsHeightFrame

/-!
# The degree of a product lattice for a block-diagonal period family

For full lattices `L_A ⊆ K^{ι_A}`, `L_B ⊆ K^{ι_B}`, the product lattice
`L_A × L_B ⊆ K^{ι_A ⊕ ι_B}` (`prodLattice`) and period data `(P_A, κ_A)`, `(P_B, κ_B)`:
if `κ ^ (g_A + g_B) = κ_A ^ g_A * κ_B ^ g_B` at every embedding, the degree of the product
lattice for the block-diagonal period matrices `fromBlocks P_A 0 0 P_B` and the scalars `κ` is
the sum of the degrees (`deg_ofPeriods_prodLattice`).

The proof computes each degree with a scaled standard frame `d e_i` contained in the lattice
(`deg_ofPeriods_eq_of_single_mem`): the index of the product is the product of the indices
(`AddSubgroup.relIndex_prod_prod`), and the Gram determinants multiply.
-/

noncomputable section

namespace New.Arakelov

open NumberField Module Matrix

/-- The relative index of a product of subgroups is the product of the relative indices. -/
lemma _root_.AddSubgroup.relIndex_prod_prod {G G' : Type*} [AddGroup G] [AddGroup G']
    (H₁ K₁ : AddSubgroup G) (H₂ K₂ : AddSubgroup G') :
    (H₁.prod H₂).relIndex (K₁.prod K₂) = H₁.relIndex K₁ * H₂.relIndex K₂ := by
  have h_map : AddSubgroup.map (K₁.subtype.prodMap K₂.subtype) ⊤ = K₁.prod K₂ := by
    ext ⟨x, y⟩
    simp only [AddSubgroup.mem_map, AddSubgroup.mem_top, true_and, AddSubgroup.mem_prod,
      Prod.exists, AddMonoidHom.coe_prodMap, Prod.map_apply, AddSubgroup.subtype_apply,
      Prod.mk.injEq]
    constructor
    · rintro ⟨a, b, rfl, rfl⟩
      exact ⟨a.2, b.2⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl⟩
  have h_comap : AddSubgroup.comap (K₁.subtype.prodMap K₂.subtype) (H₁.prod H₂) =
      (H₁.addSubgroupOf K₁).prod (H₂.addSubgroupOf K₂) := by
    ext ⟨x, y⟩
    simp [AddSubgroup.mem_prod, AddSubgroup.mem_addSubgroupOf]
  rw [← h_map, ← AddSubgroup.relIndex_comap, AddSubgroup.relIndex_top_right, h_comap,
    AddSubgroup.index_prod]
  rfl

variable {K : Type} [Field K] [NumberField K]

section Scaled

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The lattice `d 𝓞 K^ι` of `K^ι`: the vectors whose coordinates are multiples of `d` by
integers. -/
def scaledLattice (K : Type) [Field K] [NumberField K] (ι : Type) (d : 𝓞 K) :
    Submodule (𝓞 K) (ι → K) :=
  Submodule.pi Set.univ fun _ ↦ Submodule.span (𝓞 K) {(d : K)}

omit [Fintype ι] [DecidableEq ι] in
lemma mem_scaledLattice {d : 𝓞 K} {c : ι → K} :
    c ∈ scaledLattice K ι d ↔ ∀ i, ∃ a : 𝓞 K, a • (d : K) = c i := by
  simp [scaledLattice, Submodule.mem_span_singleton]

omit [DecidableEq ι] in
lemma span_range_single_eq_scaledLattice [DecidableEq ι] (d : 𝓞 K) :
    Submodule.span (𝓞 K) (Set.range fun i : ι ↦ (Pi.single i (d : K) : ι → K)) =
      scaledLattice K ι d := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    refine mem_scaledLattice.2 fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hj]⟩
  · intro c hc
    choose a ha using mem_scaledLattice.1 hc
    have h_c : c = ∑ i, a i • (Pi.single i (d : K) : ι → K) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, ha]
    rw [h_c]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The scaled standard frame `d e_i` of `K^ι`, indexed by `Fin (#ι)`. -/
def scaledFrame (K ι : Type) [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]
    (d : 𝓞 K) : Fin (Fintype.card ι) → ι → K :=
  fun j ↦ Pi.single ((Fintype.equivFin ι).symm j) (d : K)

lemma range_scaledFrame (d : 𝓞 K) : Set.range (scaledFrame K ι d) =
    Set.range fun i : ι ↦ (Pi.single i (d : K) : ι → K) := by
  ext c
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fintype.equivFin ι i, by simp [scaledFrame]⟩

lemma isFrame_scaledFrame {d : 𝓞 K} (hd : d ≠ 0) {E : Submodule (𝓞 K) (ι → K)}
    (h : ∀ i, (Pi.single i (d : K) : ι → K) ∈ E) : IsFrame K E (scaledFrame K ι d) := by
  have hd' : (d : K) ≠ 0 := by simpa using hd
  have h_eq : scaledFrame K ι d = fun j ↦ (d : K) • standardFrame K ι j := by
    funext j k
    simp [scaledFrame, standardFrame, Pi.single_apply]
  have h_ind : LinearIndependent K (scaledFrame K ι d) := by
    rw [h_eq]
    exact linearIndependent_standardFrame.units_smul fun _ ↦ Units.mk0 (d : K) hd'
  refine ⟨fun j ↦ h _, h_ind, fun x _ ↦ ?_⟩
  have h_top : Submodule.span K (Set.range (scaledFrame K ι d)) = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← (Pi.basisFun K ι).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : (Pi.single i (d : K) : ι → K) ∈ Submodule.span K (Set.range (scaledFrame K ι d)) :=
      Submodule.subset_span (by rw [range_scaledFrame]; exact ⟨i, rfl⟩)
    have h2 := Submodule.smul_mem _ (d : K)⁻¹ h1
    have h3 : (d : K)⁻¹ • (Pi.single i (d : K) : ι → K) = Pi.basisFun K ι i := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp [hd']
      · simp [hk]
    rwa [h3] at h2
  rw [h_top]
  exact Submodule.mem_top

/-- The Gram determinant of the scaled standard frame for a period family. -/
lemma gram_scaledFrame_det_re (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) (σ : K →+* ℂ) (d : 𝓞 K) :
    ((HermFam.ofPeriods P hP κ hκ).gram σ (scaledFrame K ι d)).det.re =
      κ σ ^ Fintype.card ι * Complex.normSq (P σ).det *
        Complex.normSq (σ (d : K)) ^ Fintype.card ι := by
  rw [gram_det_ofPeriods P hP κ hκ σ (scaledFrame K ι d) (Fintype.equivFin ι).symm]
  have h_smul : (embMatrix σ (scaledFrame K ι d)).submatrix id
      ((Fintype.equivFin ι).symm).symm = σ (d : K) • (1 : Matrix ι ι ℂ) := by
    ext k i
    by_cases hki : k = i
    · subst hki
      simp [embMatrix, scaledFrame]
    · simp [embMatrix, scaledFrame, Pi.single_apply, hki]
  rw [h_smul, Matrix.det_smul, Matrix.det_one, mul_one]
  have h_sq (x : ℂ) : star x * x = ((Complex.normSq x : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [h_sq, h_sq, map_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **The degree through a scaled standard frame.** If the finitely generated lattice `E`
contains the vectors `d e_i`, `d ≠ 0`, its degree for a period family is
`(log [E : d 𝓞 K^ι] − ½ Σ_σ log (κ_σ^g |det P_σ|² |σ d|^{2g})) / [K : ℚ]`. -/
theorem deg_ofPeriods_eq_of_single_mem (P : (K →+* ℂ) → Matrix ι ι ℂ)
    (hP : ∀ σ, (P σ).det ≠ 0) (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ)
    {E : Submodule (𝓞 K) (ι → K)} (hE : E.FG) {d : 𝓞 K} (hd : d ≠ 0)
    (h : ∀ i, (Pi.single i (d : K) : ι → K) ∈ E) :
    deg (HermFam.ofPeriods P hP κ hκ) E =
      (Real.log ((scaledLattice K ι d).toAddSubgroup.relIndex E.toAddSubgroup : ℝ) -
        (1 / 2) * ∑ σ : K →+* ℂ, Real.log (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det *
          Complex.normSq (σ (d : K)) ^ Fintype.card ι)) / finrank ℚ K := by
  rw [arakelovDegree_eq_degreeOfFamily _ hE (isFrame_scaledFrame hd h)]
  unfold degreeOfFamily
  rw [range_scaledFrame, span_range_single_eq_scaledLattice]
  simp only [gram_scaledFrame_det_re]

end Scaled

section Product

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

/-- The product of two lattices, in `K^{ι_A ⊕ ι_B}`. -/
def prodLattice (LA : Submodule (𝓞 K) (ιA → K)) (LB : Submodule (𝓞 K) (ιB → K)) :
    Submodule (𝓞 K) (ιA ⊕ ιB → K) :=
  (LA.prod LB).comap (LinearEquiv.sumArrowLequivProdArrow ιA ιB (𝓞 K) K :
    (ιA ⊕ ιB → K) →ₗ[𝓞 K] (ιA → K) × (ιB → K))

omit [NumberField K] [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] in
lemma mem_prodLattice {LA : Submodule (𝓞 K) (ιA → K)} {LB : Submodule (𝓞 K) (ιB → K)}
    {c : ιA ⊕ ιB → K} :
    c ∈ prodLattice LA LB ↔ c ∘ Sum.inl ∈ LA ∧ c ∘ Sum.inr ∈ LB := Iff.rfl

omit [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] in
lemma scaledLattice_sum (d : 𝓞 K) :
    scaledLattice K (ιA ⊕ ιB) d = prodLattice (scaledLattice K ιA d) (scaledLattice K ιB d) := by
  ext c
  rw [mem_prodLattice, mem_scaledLattice, mem_scaledLattice, mem_scaledLattice]
  exact ⟨fun h ↦ ⟨fun i ↦ h (Sum.inl i), fun j ↦ h (Sum.inr j)⟩,
    fun h s ↦ Sum.casesOn s h.1 h.2⟩

omit [NumberField K] [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] in
/-- The index of a product lattice in a product lattice. -/
lemma relIndex_prodLattice (FA LA : Submodule (𝓞 K) (ιA → K))
    (FB LB : Submodule (𝓞 K) (ιB → K)) :
    (prodLattice FA FB).toAddSubgroup.relIndex (prodLattice LA LB).toAddSubgroup =
      FA.toAddSubgroup.relIndex LA.toAddSubgroup * FB.toAddSubgroup.relIndex LB.toAddSubgroup := by
  let Φ : (ιA ⊕ ιB → K) ≃+ (ιA → K) × (ιB → K) :=
    (LinearEquiv.sumArrowLequivProdArrow ιA ιB (𝓞 K) K).toAddEquiv
  have h1 (X : Submodule (𝓞 K) (ιA → K)) (Y : Submodule (𝓞 K) (ιB → K)) :
      (prodLattice X Y).toAddSubgroup =
        AddSubgroup.comap Φ.toAddMonoidHom (X.toAddSubgroup.prod Y.toAddSubgroup) := rfl
  rw [h1, h1, AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective
    Φ.surjective, AddSubgroup.relIndex_prod_prod]

omit [NumberField K] [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB] in
lemma prodLattice_fg {LA : Submodule (𝓞 K) (ιA → K)} {LB : Submodule (𝓞 K) (ιB → K)}
    (hA : LA.FG) (hB : LB.FG) : (prodLattice LA LB).FG := by
  have h : prodLattice LA LB = (LA.prod LB).map
      ((LinearEquiv.sumArrowLequivProdArrow ιA ιB (𝓞 K) K).symm :
        (ιA → K) × (ιB → K) →ₗ[𝓞 K] (ιA ⊕ ιB → K)) := by
    rw [prodLattice, Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]
  rw [h]
  exact (hA.prod hB).map _

/-- **The degree of a product lattice** for block-diagonal period matrices and scalars `κ`
with `κ ^ (g_A + g_B) = κ_A ^ g_A * κ_B ^ g_B` is the sum of the degrees. -/
theorem deg_ofPeriods_prodLattice (PA : (K →+* ℂ) → Matrix ιA ιA ℂ)
    (hPA : ∀ σ, (PA σ).det ≠ 0) (κA : (K →+* ℂ) → ℝ) (hκA : ∀ σ, 0 < κA σ)
    (PB : (K →+* ℂ) → Matrix ιB ιB ℂ) (hPB : ∀ σ, (PB σ).det ≠ 0) (κB : (K →+* ℂ) → ℝ)
    (hκB : ∀ σ, 0 < κB σ) (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ)
    (hκ_pow : ∀ σ, κ σ ^ (Fintype.card ιA + Fintype.card ιB) =
      κA σ ^ Fintype.card ιA * κB σ ^ Fintype.card ιB)
    (hP : ∀ σ, (Matrix.fromBlocks (PA σ) 0 0 (PB σ)).det ≠ 0)
    {LA : Submodule (𝓞 K) (ιA → K)} {LB : Submodule (𝓞 K) (ιB → K)} (hA : LA.FG) (hB : LB.FG)
    {d : 𝓞 K} (hd : d ≠ 0) (hdA : ∀ i, (Pi.single i (d : K) : ιA → K) ∈ LA)
    (hdB : ∀ j, (Pi.single j (d : K) : ιB → K) ∈ LB) :
    deg (HermFam.ofPeriods (fun σ ↦ Matrix.fromBlocks (PA σ) 0 0 (PB σ)) hP κ hκ)
        (prodLattice LA LB) =
      deg (HermFam.ofPeriods PA hPA κA hκA) LA + deg (HermFam.ofPeriods PB hPB κB hκB) LB := by
  have h_single (s : ιA ⊕ ιB) : (Pi.single s (d : K) : ιA ⊕ ιB → K) ∈ prodLattice LA LB := by
    rw [mem_prodLattice]
    rcases s with i | j
    · refine ⟨?_, ?_⟩
      · have : (Pi.single (Sum.inl i) (d : K) : ιA ⊕ ιB → K) ∘ Sum.inl = Pi.single i (d : K) := by
          funext k
          simp [Pi.single_apply]
        rw [this]
        exact hdA i
      · have : (Pi.single (Sum.inl i) (d : K) : ιA ⊕ ιB → K) ∘ Sum.inr = 0 := by
          funext k
          simp
        rw [this]
        exact Submodule.zero_mem _
    · refine ⟨?_, ?_⟩
      · have : (Pi.single (Sum.inr j) (d : K) : ιA ⊕ ιB → K) ∘ Sum.inl = 0 := by
          funext k
          simp
        rw [this]
        exact Submodule.zero_mem _
      · have : (Pi.single (Sum.inr j) (d : K) : ιA ⊕ ιB → K) ∘ Sum.inr = Pi.single j (d : K) := by
          funext k
          simp [Pi.single_apply]
        rw [this]
        exact hdB j
  rw [deg_ofPeriods_eq_of_single_mem _ hP κ hκ (prodLattice_fg hA hB) hd h_single,
    deg_ofPeriods_eq_of_single_mem PA hPA κA hκA hA hd hdA,
    deg_ofPeriods_eq_of_single_mem PB hPB κB hκB hB hd hdB, scaledLattice_sum,
    relIndex_prodLattice, Fintype.card_sum]
  -- the indices are not zero
  have hiA : (scaledLattice K ιA d).toAddSubgroup.relIndex LA.toAddSubgroup ≠ 0 := by
    rw [← span_range_single_eq_scaledLattice, ← range_scaledFrame]
    exact (isFrame_scaledFrame hd hdA).relIndex_ne_zero hA
  have hiB : (scaledLattice K ιB d).toAddSubgroup.relIndex LB.toAddSubgroup ≠ 0 := by
    rw [← span_range_single_eq_scaledLattice, ← range_scaledFrame]
    exact (isFrame_scaledFrame hd hdB).relIndex_ne_zero hB
  have h_sum : ∑ σ : K →+* ℂ, Real.log (κ σ ^ (Fintype.card ιA + Fintype.card ιB) *
      Complex.normSq (Matrix.fromBlocks (PA σ) 0 0 (PB σ)).det *
        Complex.normSq (σ (d : K)) ^ (Fintype.card ιA + Fintype.card ιB)) =
      ∑ σ : K →+* ℂ, Real.log (κA σ ^ Fintype.card ιA * Complex.normSq (PA σ).det *
        Complex.normSq (σ (d : K)) ^ Fintype.card ιA) +
      ∑ σ : K →+* ℂ, Real.log (κB σ ^ Fintype.card ιB * Complex.normSq (PB σ).det *
        Complex.normSq (σ (d : K)) ^ Fintype.card ιB) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hd' : σ (d : K) ≠ 0 := by
      rw [Ne, map_eq_zero]
      simpa using hd
    have h1 : 0 < κA σ ^ Fintype.card ιA * Complex.normSq (PA σ).det *
        Complex.normSq (σ (d : K)) ^ Fintype.card ιA :=
      mul_pos (mul_pos (pow_pos (hκA σ) _) (Complex.normSq_pos.2 (hPA σ)))
        (pow_pos (Complex.normSq_pos.2 hd') _)
    have h2 : 0 < κB σ ^ Fintype.card ιB * Complex.normSq (PB σ).det *
        Complex.normSq (σ (d : K)) ^ Fintype.card ιB :=
      mul_pos (mul_pos (pow_pos (hκB σ) _) (Complex.normSq_pos.2 (hPB σ)))
        (pow_pos (Complex.normSq_pos.2 hd') _)
    rw [← Real.log_mul h1.ne' h2.ne', hκ_pow σ, Matrix.det_fromBlocks_zero₁₂, map_mul, pow_add]
    congr 1
    ring
  rw [h_sum, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 hiA) (Nat.cast_ne_zero.2 hiB)]
  ring

end Product

end New.Arakelov

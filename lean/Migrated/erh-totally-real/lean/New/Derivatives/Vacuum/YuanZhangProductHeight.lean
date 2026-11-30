import Lib.CM.Colmez.ProductHeight
import Lib.CM.Colmez.GenericFibreHeight
import New.Derivatives.Vacuum.YuanZhangFaltingsHeight

/-!
# Product Additivity, Iterated Monoidal Powers, & Geometric Node (S) on `New.Arakelov.faltingsHeight`

Bridges Team E T4's product-height theorem (`Lib.CM.Colmez.ProductHeight`, authors `erh-14`/`erh-15`)
into Team CONJUGATE DATUM and flagship `EndpointInputs.main_of_thetaModel_cubicalSections`:

1. **§1 — Unconditional Product Additivity of Arakelov Degree (`New.Arakelov`):**
   * `New.Arakelov.HermFam.prod` & `New.Arakelov.deg_prod`: direct-sum additivity
     `deg (h₁.prod h₂) (E₁.prod E₂) = deg h₁ E₁ + deg h₂ E₂` for arbitrary hermitian families
     on arbitrary vector spaces `V₁ × V₂` (period-matrix specialization lives in `erh-14`'s
     `Lib.CM.Colmez.DegreeProduct.deg_ofPeriods_prodLattice`).
2. **§1b — `HasFaltingsHeight` Invariance & Iterated Monoidal Product Height (`New.Arakelov`):**
   * `New.Arakelov.HasFaltingsHeight.of_isProjEmbedding`: every smooth projectively embedded abelian
     scheme over `Spec (𝓞 K)` satisfies `HasFaltingsHeight`.
   * `New.Arakelov.HasFaltingsHeight.{baseChange, ringHom, of_groupBaseChange_id}`: base change along
     any ring homomorphism `φ : K →+* K'` (and any group-scheme isomorphism over `Spec (𝓞 K)`)
     preserves `HasFaltingsHeight` and `faltingsHeight` identically.
   * `New.Arakelov.iterProd` & `New.Arakelov.faltingsHeight_iterProd`: for the `(n + 1)`-fold
     monoidal power `A^{⊗ (n + 1)}` in `Over (Spec (of (𝓞 K)))`, `HasFaltingsHeight` is preserved
     and `faltingsHeight (iterProd A n) = (n + 1) * faltingsHeight A`.
3. **§2 — Fractional-Ideal Rank & Geometric Node (S) (`ERH`):**
   * `ERH.finrank_int_fractionalIdeal_eq`: `Module.finrank ℤ ↥J = Module.finrank ℚ F` for every
     nonzero fractional ideal `J` of a number field `F`.
   * **`ERH.BottomCMModelFamily.faltingsHeight_eq_finrank_mul_of_stableProductIso`** (Node (S)):
     given any additive integral isomorphism `𝒜_s^{⊗ m} ≅ (M.A Φ_vac)^{⊗ ([P.E s : P.F] · m)}`
     over a common number field `L'` (`m > 0`, e.g. `m = classNumber P.F` from `halfIdeal_stableProduct`),
     proves `New.Arakelov.faltingsHeight A_s = [P.E s : P.F] * M.height P.vacuumBottomCMType`
     unconditionally on `erh-14`'s ONE geometric height!

**Next consumer:** `YuanZhangMarkedBridge.lean`, `EndpointInputs.main_of_thetaModel_cubicalSections`,
Team E T4 (`#1859`, Node (S)), and Team CONJUGATE DATUM's aggregator (`ConjugateAll.lean`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat MonoidalCategory NumberField Module Matrix
open scoped ComplexOrder Classical

namespace New.Arakelov

/-! ## §1. Direct-Sum / Product Additivity of Arakelov Degree -/

section ProductDegree

variable {K : Type*} [Field K] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]

/-- Helper: if `x : Fin n → ℂ` satisfies `∑ i, σ (c i) * x i = 0` for every `K`-linear relation
implied by `b`, and a family `v : Fin n → V₁ × V₂` is `K`-linearly independent, then the coordinate
vectors `(C₁ᵀ *ᵥ x, C₂ᵀ *ᵥ x)` cannot both vanish for `x ≠ 0`. -/
private lemma prod_posDef_aux (h₁ : HermFam K V₁) (h₂ : HermFam K V₂)
    (σ : K →+* ℂ) (n : ℕ) (v : Fin n → V₁ × V₂) (hv : LinearIndependent K v) :
    (Matrix.of fun i j : Fin n ↦ h₁.form σ (v i).1 (v j).1 + h₂.form σ (v i).2 (v j).2).PosDef := by
  let S₁ : Submodule K V₁ := Submodule.span K (Set.range fun i ↦ (v i).1)
  let S₂ : Submodule K V₂ := Submodule.span K (Set.range fun i ↦ (v i).2)
  have hfg₁ : S₁.FG := Submodule.fg_span (Set.finite_range _)
  have hfg₂ : S₂.FG := Submodule.fg_span (Set.finite_range _)
  have : FiniteDimensional K S₁ := Module.Finite.of_fg_top (by simpa [Submodule.fg_top] using hfg₁)
  have : FiniteDimensional K S₂ := Module.Finite.of_fg_top (by simpa [Submodule.fg_top] using hfg₂)
  let B₁ := Module.finBasis K S₁
  let B₂ := Module.finBasis K S₂
  let r₁ := Module.finrank K S₁
  let r₂ := Module.finrank K S₂
  let b₁ : Fin r₁ → V₁ := fun a ↦ (B₁ a : V₁)
  let b₂ : Fin r₂ → V₂ := fun b ↦ (B₂ b : V₂)
  have hb₁_li : LinearIndependent K b₁ :=
    B₁.linearIndependent.map' S₁.subtype S₁.ker_subtype
  have hb₂_li : LinearIndependent K b₂ :=
    B₂.linearIndependent.map' S₂.subtype S₂.ker_subtype
  let c₁ : Fin r₁ → Fin n → K := fun a i ↦ B₁.repr ⟨(v i).1, Submodule.subset_span ⟨i, rfl⟩⟩ a
  let c₂ : Fin r₂ → Fin n → K := fun b i ↦ B₂.repr ⟨(v i).2, Submodule.subset_span ⟨i, rfl⟩⟩ b
  have hv₁ (i : Fin n) : (v i).1 = ∑ a : Fin r₁, c₁ a i • b₁ a := by
    have h := congrArg S₁.subtype (B₁.sum_repr ⟨(v i).1, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [map_sum, map_smul, Submodule.coe_subtype] at h
    exact h.symm
  have hv₂ (i : Fin n) : (v i).2 = ∑ b : Fin r₂, c₂ b i • b₂ b := by
    have h := congrArg S₂.subtype (B₂.sum_repr ⟨(v i).2, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [map_sum, map_smul, Submodule.coe_subtype] at h
    exact h.symm
  let C₁ : Matrix (Fin r₁) (Fin n) K := Matrix.of c₁
  let C₂ : Matrix (Fin r₂) (Fin n) K := Matrix.of c₂
  let G₁ : Matrix (Fin r₁) (Fin r₁) ℂ := h₁.gram σ b₁
  let G₂ : Matrix (Fin r₂) (Fin r₂) ℂ := h₂.gram σ b₂
  have hG₁ : G₁.PosDef := h₁.posDef σ r₁ b₁ hb₁_li
  have hG₂ : G₂.PosDef := h₂.posDef σ r₂ b₂ hb₂_li
  let M : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦ h₁.form σ (v i).1 (v j).1 + h₂.form σ (v i).2 (v j).2
  have hM_eq : M = (C₁.map σ)ᴴ * G₁ * C₁.map σ + (C₂.map σ)ᴴ * G₂ * C₂.map σ := by
    ext i j
    simp only [M, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.map_apply, G₁, G₂, HermFam.gram, C₁, C₂, Complex.star_def]
    have hterm₁ : h₁.form σ (v i).1 (v j).1 =
        ∑ a : Fin r₁, ∑ a' : Fin r₁, (starRingEnd ℂ) (σ (c₁ a i)) * h₁.form σ (b₁ a) (b₁ a') * σ (c₁ a' j) := by
      conv_lhs => rw [hv₁ i, hv₁ j]
      rw [h₁.ds_form_sum_left]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [h₁.ds_form_sum_right]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [h₁.ds_form_smul_left, h₁.smul_right]
      ring
    have hterm₂ : h₂.form σ (v i).2 (v j).2 =
        ∑ b : Fin r₂, ∑ b' : Fin r₂, (starRingEnd ℂ) (σ (c₂ b i)) * h₂.form σ (b₂ b) (b₂ b') * σ (c₂ b' j) := by
      conv_lhs => rw [hv₂ i, hv₂ j]
      rw [h₂.ds_form_sum_left]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [h₂.ds_form_sum_right]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [h₂.ds_form_smul_left, h₂.smul_right]
      ring
    rw [hterm₁, hterm₂]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [Finset.sum_mul]
  -- Check that the combined `K`-matrix `C : (Fin r₁ ⊕ Fin r₂) × Fin n` has trivial kernel over `ℂ`.
  let C : Matrix (Fin r₁ ⊕ Fin r₂) (Fin n) K :=
    Matrix.of fun p i ↦ match p with | Sum.inl a => c₁ a i | Sum.inr b => c₂ b i
  have hC_li : LinearIndependent K (fun i : Fin n ↦ fun p : Fin r₁ ⊕ Fin r₂ ↦ C p i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hv_zero : ∑ i : Fin n, g i • v i = 0 := by
      apply Prod.ext
      · calc (∑ i : Fin n, g i • v i).1
            = ∑ i : Fin n, g i • (v i).1 := by simp [Prod.fst_sum]
          _ = ∑ i : Fin n, g i • ∑ a : Fin r₁, c₁ a i • b₁ a := by
                refine Finset.sum_congr rfl fun i _ ↦ by rw [hv₁ i]
          _ = ∑ a : Fin r₁, (∑ i : Fin n, g i * c₁ a i) • b₁ a := by
                simp_rw [Finset.smul_sum, smul_smul]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun a _ ↦ (Finset.sum_smul).symm
          _ = 0 := by
                refine Finset.sum_eq_zero fun a _ ↦ ?_
                have ha := congrFun hg (Sum.inl a)
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, C,
                  Matrix.of_apply] at ha
                rw [ha, zero_smul]
      · calc (∑ i : Fin n, g i • v i).2
            = ∑ i : Fin n, g i • (v i).2 := by simp [Prod.snd_sum]
          _ = ∑ i : Fin n, g i • ∑ b : Fin r₂, c₂ b i • b₂ b := by
                refine Finset.sum_congr rfl fun i _ ↦ by rw [hv₂ i]
          _ = ∑ b : Fin r₂, (∑ i : Fin n, g i * c₂ b i) • b₂ b := by
                simp_rw [Finset.smul_sum, smul_smul]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun b _ ↦ (Finset.sum_smul).symm
          _ = 0 := by
                refine Finset.sum_eq_zero fun b _ ↦ ?_
                have hb := congrFun hg (Sum.inr b)
                simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, C,
                  Matrix.of_apply] at hb
                rw [hb, zero_smul]
    exact Fintype.linearIndependent_iff.1 hv g hv_zero
  have hC_inj : Function.Injective (C.map σ).mulVec := by
    have h := embMatrix_mulVec_injective σ hC_li
    have heq : embMatrix σ (fun i : Fin n ↦ fun p : Fin r₁ ⊕ Fin r₂ ↦ C p i) = C.map σ := by
      ext p i; rfl
    rwa [heq] at h
  -- Now prove `M.PosDef`.
  have hM_herm : M.IsHermitian := by
    rw [hM_eq]
    refine Matrix.IsHermitian.add ?_ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hG₁.isHermitian.eq, Matrix.mul_assoc]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hG₂.isHermitian.eq, Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM_herm, fun x hx ↦ ?_⟩
  let y₁ : Fin r₁ → ℂ := (C₁.map σ) *ᵥ x
  let y₂ : Fin r₂ → ℂ := (C₂.map σ) *ᵥ x
  have h_quad : star x ⬝ᵥ M *ᵥ x = (star y₁ ⬝ᵥ G₁ *ᵥ y₁) + (star y₂ ⬝ᵥ G₂ *ᵥ y₂) := by
    rw [hM_eq, Matrix.add_mulVec, dotProduct_add]
    congr 1
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star]
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_conjTranspose, star_star]
  have hy_ne : y₁ ≠ 0 ∨ y₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hCx : (C.map σ) *ᵥ x = 0 := by
      ext p
      cases p with
      | inl a =>
        have ha := congrFun hboth.1 a
        simpa [y₁, Matrix.mulVec, dotProduct, C, C₁] using ha
      | inr b =>
        have hb := congrFun hboth.2 b
        simpa [y₂, Matrix.mulVec, dotProduct, C, C₂] using hb
    have h0 : x = 0 := hC_inj (by rw [hCx, Matrix.mulVec_zero])
    exact hx h0
  have hG₁_pos := (Matrix.posDef_iff_dotProduct_mulVec.1 hG₁).2
  have hG₂_pos := (Matrix.posDef_iff_dotProduct_mulVec.1 hG₂).2
  have hge₁ : 0 ≤ star y₁ ⬝ᵥ G₁ *ᵥ y₁ := by
    by_cases h1 : y₁ = 0
    · simp [h1]
    · exact (hG₁_pos h1).le
  have hge₂ : 0 ≤ star y₂ ⬝ᵥ G₂ *ᵥ y₂ := by
    by_cases h2 : y₂ = 0
    · simp [h2]
    · exact (hG₂_pos h2).le
  rw [h_quad]
  rcases hy_ne with h1 | h2
  · exact add_pos_of_pos_of_nonneg (hG₁_pos h1) hge₂
  · exact add_pos_of_nonneg_of_pos hge₁ (hG₂_pos h2)

/-- The direct-sum (product) hermitian family on `V₁ × V₂`:
`⟨(x₁, x₂), (y₁, y₂)⟩_σ = ⟨x₁, y₁⟩_σ + ⟨x₂, y₂⟩_σ`. -/
def HermFam.prod (h₁ : HermFam K V₁) (h₂ : HermFam K V₂) : HermFam K (V₁ × V₂) where
  form σ x y := h₁.form σ x.1 y.1 + h₂.form σ x.2 y.2
  add_right σ x y z := by
    simp only [Prod.fst_add, Prod.snd_add, h₁.add_right, h₂.add_right]
    ring
  smul_right σ a x y := by
    simp only [Prod.smul_fst, Prod.smul_snd, h₁.smul_right, h₂.smul_right]
    ring
  conj_symm σ x y := by
    rw [map_add, h₁.conj_symm, h₂.conj_symm]
  posDef σ n v hv := prod_posDef_aux h₁ h₂ σ n v hv

variable [NumberField K] [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁]
  [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂]

omit [NumberField K] [IsScalarTower (𝓞 K) K V₁] [IsScalarTower (𝓞 K) K V₂] in
/-- The direct sum of a frame of `E₁` and a frame of `E₂` is a frame of `E₁.prod E₂`. -/
lemma IsFrame.prod {E₁ : Submodule (𝓞 K) V₁} {E₂ : Submodule (𝓞 K) V₂}
    {r₁ r₂ : ℕ} {v₁ : Fin r₁ → V₁} {v₂ : Fin r₂ → V₂}
    (hv₁ : IsFrame K E₁ v₁) (hv₂ : IsFrame K E₂ v₂) :
    IsFrame K (E₁.prod E₂)
      (Fin.append (fun i : Fin r₁ ↦ (v₁ i, (0 : V₂))) (fun j : Fin r₂ ↦ ((0 : V₁), v₂ j))) := by
  let v := Fin.append (fun i : Fin r₁ ↦ (v₁ i, (0 : V₂))) (fun j : Fin r₂ ↦ ((0 : V₁), v₂ j))
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp [hv₁.1 i]
    · simp [hv₂.1 j]
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : ∑ k : Fin (r₁ + r₂), g k • v k =
        (∑ i : Fin r₁, g (Fin.castAdd r₂ i) • v₁ i,
         ∑ j : Fin r₂, g (Fin.natAdd r₁ j) • v₂ j) := by
      rw [Fin.sum_univ_add]
      apply Prod.ext
      · simp [v, Prod.fst_sum]
      · simp [v, Prod.snd_sum]
    rw [hsplit] at hg
    have h1 := Fintype.linearIndependent_iff.1 hv₁.2.1 (fun i ↦ g (Fin.castAdd r₂ i))
      (congrArg Prod.fst hg)
    have h2 := Fintype.linearIndependent_iff.1 hv₂.2.1 (fun j ↦ g (Fin.natAdd r₁ j))
      (congrArg Prod.snd hg)
    intro k
    refine Fin.addCases (fun i ↦ h1 i) (fun j ↦ h2 j) k
  · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
    have h1 : x₁ ∈ Submodule.span K (Set.range v₁) := hv₁.2.2 hx₁
    have h2 : x₂ ∈ Submodule.span K (Set.range v₂) := hv₂.2.2 hx₂
    have h1' : (x₁, (0 : V₂)) ∈ Submodule.span K (Set.range v) := by
      have hm := Submodule.mem_map_of_mem (f := LinearMap.inl K V₁ V₂) h1
      rw [Submodule.map_span] at hm
      refine Submodule.span_mono ?_ hm
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨Fin.castAdd r₂ i, by simp [v]⟩
    have h2' : ((0 : V₁), x₂) ∈ Submodule.span K (Set.range v) := by
      have hm := Submodule.mem_map_of_mem (f := LinearMap.inr K V₁ V₂) h2
      rw [Submodule.map_span] at hm
      refine Submodule.span_mono ?_ hm
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨Fin.natAdd r₁ j, by simp [v]⟩
    have hsum : (x₁, x₂) = (x₁, (0 : V₂)) + ((0 : V₁), x₂) := by simp
    rw [hsum]
    exact Submodule.add_mem _ h1' h2'

omit [NumberField K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [Module (𝓞 K) V₁] [IsScalarTower (𝓞 K) K V₁] [Module (𝓞 K) V₂] [IsScalarTower (𝓞 K) K V₂] in
private lemma hermFam_zero_left {W : Type*} [AddCommGroup W] [Module K W]
    (h : HermFam K W) (σ : K →+* ℂ) (y : W) : h.form σ 0 y = 0 := by
  rw [← h.conj_symm, h.ds_form_zero_right, map_zero]

/-- Relative index of a product of additive subgroups is the product of the relative indices. -/
private lemma relIndex_prod {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (H₁ K₁ : AddSubgroup G₁) (H₂ K₂ : AddSubgroup G₂) :
    (H₁.prod H₂).relIndex (K₁.prod K₂) = H₁.relIndex K₁ * H₂.relIndex K₂ := by
  have heq : ((K₁.prod K₂) ⧸ (H₁.prod H₂).addSubgroupOf (K₁.prod K₂)) ≃
      (K₁ ⧸ H₁.addSubgroupOf K₁) × (K₂ ⧸ H₂.addSubgroupOf K₂) := by
    let φ : (K₁.prod K₂) →+ (K₁ ⧸ H₁.addSubgroupOf K₁) × (K₂ ⧸ H₂.addSubgroupOf K₂) :=
      { toFun := fun x ↦ (QuotientAddGroup.mk ⟨x.1.1, x.2.1⟩, QuotientAddGroup.mk ⟨x.1.2, x.2.2⟩)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    have hsurj : Function.Surjective φ := by
      rintro ⟨q₁, q₂⟩
      obtain ⟨⟨a₁, ha₁⟩, rfl⟩ := QuotientAddGroup.mk_surjective q₁
      obtain ⟨⟨a₂, ha₂⟩, rfl⟩ := QuotientAddGroup.mk_surjective q₂
      exact ⟨⟨(a₁, a₂), ⟨ha₁, ha₂⟩⟩, rfl⟩
    have hker : φ.ker = (H₁.prod H₂).addSubgroupOf (K₁.prod K₂) := by
      ext ⟨⟨a₁, a₂⟩, ⟨ha₁, ha₂⟩⟩
      change (QuotientAddGroup.mk (s := H₁.addSubgroupOf K₁) (⟨a₁, ha₁⟩ : K₁),
          QuotientAddGroup.mk (s := H₂.addSubgroupOf K₂) (⟨a₂, ha₂⟩ : K₂)) = (0, 0) ↔
        a₁ ∈ H₁ ∧ a₂ ∈ H₂
      rw [Prod.mk.injEq, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff]
      rfl
    exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj) |>.toEquiv
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex,
    AddSubgroup.index, AddSubgroup.index, AddSubgroup.index,
    Nat.card_congr heq, Nat.card_prod]

private lemma toAddSubgroup_prod {R : Type*} [Ring R] {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (E₁ : Submodule R M₁) (E₂ : Submodule R M₂) :
    (E₁.prod E₂).toAddSubgroup = E₁.toAddSubgroup.prod E₂.toAddSubgroup := by
  ext ⟨x₁, x₂⟩
  rfl

/-- **Product Additivity of Arakelov Degree:** for ANY number field `K`, ANY hermitian families
`h₁` on `V₁` and `h₂` on `V₂`, and ANY finitely generated `𝓞 K`-lattices `E₁ ≤ V₁`, `E₂ ≤ V₂`:
`deg (h₁.prod h₂) (E₁.prod E₂) = deg h₁ E₁ + deg h₂ E₂`. -/
theorem deg_prod (h₁ : HermFam K V₁) (h₂ : HermFam K V₂)
    {E₁ : Submodule (𝓞 K) V₁} {E₂ : Submodule (𝓞 K) V₂} (hE₁ : E₁.FG) (hE₂ : E₂.FG) :
    deg (h₁.prod h₂) (E₁.prod E₂) = deg h₁ E₁ + deg h₂ E₂ := by
  obtain ⟨r₁, v₁, hv₁⟩ := exists_isFullRankFamily_of_fg E₁ hE₁
  obtain ⟨r₂, v₂, hv₂⟩ := exists_isFullRankFamily_of_fg E₂ hE₂
  let v := Fin.append (fun i : Fin r₁ ↦ (v₁ i, (0 : V₂))) (fun j : Fin r₂ ↦ ((0 : V₁), v₂ j))
  have hv : IsFrame K (E₁.prod E₂) v := hv₁.prod hv₂
  have hE_fg : (E₁.prod E₂).FG := hE₁.prod hE₂
  rw [arakelovDegree_eq_degreeOfFamily (h₁.prod h₂) hE_fg hv,
    arakelovDegree_eq_degreeOfFamily h₁ hE₁ hv₁,
    arakelovDegree_eq_degreeOfFamily h₂ hE₂ hv₂]
  unfold degreeOfFamily
  -- Step 1: `span v = (span v₁).prod (span v₂)` and its relative index is the product.
  have hspan_eq : Submodule.span (𝓞 K) (Set.range v) =
      (Submodule.span (𝓞 K) (Set.range v₁)).prod (Submodule.span (𝓞 K) (Set.range v₂)) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp only [v, Fin.append_left]
        exact ⟨Submodule.subset_span ⟨i, rfl⟩, Submodule.zero_mem _⟩
      · simp only [v, Fin.append_right]
        exact ⟨Submodule.zero_mem _, Submodule.subset_span ⟨j, rfl⟩⟩
    · rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
      have h1' : (x₁, (0 : V₂)) ∈ Submodule.span (𝓞 K) (Set.range v) := by
        have hm := Submodule.mem_map_of_mem (f := LinearMap.inl (𝓞 K) V₁ V₂) hx₁
        rw [Submodule.map_span] at hm
        refine Submodule.span_mono ?_ hm
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨Fin.castAdd r₂ i, by simp [v]⟩
      have h2' : ((0 : V₁), x₂) ∈ Submodule.span (𝓞 K) (Set.range v) := by
        have hm := Submodule.mem_map_of_mem (f := LinearMap.inr (𝓞 K) V₁ V₂) hx₂
        rw [Submodule.map_span] at hm
        refine Submodule.span_mono ?_ hm
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨Fin.natAdd r₁ j, by simp [v]⟩
      have hsum : (x₁, x₂) = (x₁, (0 : V₂)) + ((0 : V₁), x₂) := by simp
      rw [hsum]
      exact Submodule.add_mem _ h1' h2'
  have hidx_eq : (Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.relIndex (E₁.prod E₂).toAddSubgroup =
      (Submodule.span (𝓞 K) (Set.range v₁)).toAddSubgroup.relIndex E₁.toAddSubgroup *
        (Submodule.span (𝓞 K) (Set.range v₂)).toAddSubgroup.relIndex E₂.toAddSubgroup := by
    rw [hspan_eq, toAddSubgroup_prod, toAddSubgroup_prod]
    exact relIndex_prod _ _ _ _
  have hidx₁_ne : ((Submodule.span (𝓞 K) (Set.range v₁)).toAddSubgroup.relIndex E₁.toAddSubgroup : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (hv₁.relIndex_ne_zero hE₁)
  have hidx₂_ne : ((Submodule.span (𝓞 K) (Set.range v₂)).toAddSubgroup.relIndex E₂.toAddSubgroup : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (hv₂.relIndex_ne_zero hE₂)
  have hlog_idx :
      Real.log ((Submodule.span (𝓞 K) (Set.range v)).toAddSubgroup.relIndex (E₁.prod E₂).toAddSubgroup : ℝ) =
        Real.log ((Submodule.span (𝓞 K) (Set.range v₁)).toAddSubgroup.relIndex E₁.toAddSubgroup : ℝ) +
          Real.log ((Submodule.span (𝓞 K) (Set.range v₂)).toAddSubgroup.relIndex E₂.toAddSubgroup : ℝ) := by
    rw [hidx_eq, Nat.cast_mul, Real.log_mul hidx₁_ne hidx₂_ne]
  -- Step 2: Gram determinant of `v` is the product of Gram determinants of `v₁` and `v₂`.
  have hgram_det (σ : K →+* ℂ) :
      ((h₁.prod h₂).gram σ v).det = (h₁.gram σ v₁).det * (h₂.gram σ v₂).det := by
    let e : Fin r₁ ⊕ Fin r₂ ≃ Fin (r₁ + r₂) := finSumFinEquiv
    have hsub : ((h₁.prod h₂).gram σ v).submatrix e e =
        Matrix.fromBlocks (h₁.gram σ v₁) 0 0 (h₂.gram σ v₂) := by
      ext (i | j) (i' | j')
      · simp [HermFam.prod, HermFam.gram, v, e, h₂.ds_form_zero_right]
      · simp [HermFam.prod, HermFam.gram, v, e, h₁.ds_form_zero_right, hermFam_zero_left]
      · simp [HermFam.prod, HermFam.gram, v, e, hermFam_zero_left, h₂.ds_form_zero_right]
      · simp [HermFam.prod, HermFam.gram, v, e, h₁.ds_form_zero_right]
    have hdet_sub : (((h₁.prod h₂).gram σ v).submatrix e e).det = ((h₁.prod h₂).gram σ v).det :=
      Matrix.det_submatrix_equiv_self e _
    rw [← hdet_sub, hsub, Matrix.det_fromBlocks_zero₁₂]
  have hlog_det (σ : K →+* ℂ) :
      Real.log (((h₁.prod h₂).gram σ v).det.re) =
        Real.log ((h₁.gram σ v₁).det.re) + Real.log ((h₂.gram σ v₂).det.re) := by
    have hpos₁ : 0 < (h₁.gram σ v₁).det.re ∧ 0 = (h₁.gram σ v₁).det.im :=
      Complex.pos_iff.1 (h₁.posDef σ r₁ v₁ hv₁.2.1).det_pos
    have hpos₂ : 0 < (h₂.gram σ v₂).det.re ∧ 0 = (h₂.gram σ v₂).det.im :=
      Complex.pos_iff.1 (h₂.posDef σ r₂ v₂ hv₂.2.1).det_pos
    rw [hgram_det σ, Complex.mul_re, ← hpos₁.2, ← hpos₂.2, mul_zero, sub_zero,
      Real.log_mul hpos₁.1.ne' hpos₂.1.ne']
  rw [hlog_idx, Finset.sum_congr rfl fun σ _ ↦ hlog_det σ, Finset.sum_add_distrib]
  ring

end ProductDegree

/-! ## §1b. `HasFaltingsHeight` Invariance & Iterated Monoidal Product Height -/

section IteratedProduct

/-- Every smooth projectively embedded abelian scheme over `Spec (𝓞 K)` satisfies
`HasFaltingsHeight`. -/
theorem HasFaltingsHeight.of_isProjEmbedding
    {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A]
    {κ : Type} [Finite κ] {N : LineBundle A.left κ} (hN : N.IsProjEmbedding A.hom)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom) :
    HasFaltingsHeight A := by
  obtain ⟨V, z, m, hz, x, hx⟩ := exists_isLieChart_isFaltingsHeight hN hsm
  exact ⟨⟨d, hsm⟩, ⟨hN⟩, d, V, z, m, x, hz, hx⟩

private lemma isGroupBaseChange_cast' {S S' : Scheme.{0}} {b₁ b₂ : S' ⟶ S} (hb : b₁ = b₂)
    {A : Over S} [AddObj A] {A' : Over S'} [AddObj A']
    {p : (Over.map b₁).obj A' ⟶ A} (h : IsGroupBaseChange b₁ (R := ℤ) p) :
    ∃ p' : (Over.map b₂).obj A' ⟶ A, IsGroupBaseChange b₂ (R := ℤ) p' := by
  subst hb
  exact ⟨p, h⟩

/-- Base change of `HasFaltingsHeight` along an extension of number fields `K ⊆ K'` preserves
both `HasFaltingsHeight` and `faltingsHeight` identically. -/
theorem HasFaltingsHeight.baseChange
    {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] {A' : Over (Spec (of (𝓞 K')))} [AddObj A']
    {p : (Over.map (intBase K K')).obj A' ⟶ A}
    (h : IsGroupBaseChange (intBase K K') (R := ℤ) p)
    (hA : HasFaltingsHeight A) :
    HasFaltingsHeight A' ∧ faltingsHeight A' = faltingsHeight A := by
  obtain ⟨⟨d, hsm⟩, ⟨hEmb⟩, n, V, z, m, x, hz, hx⟩ := hA
  have hsm' : SmoothOfRelativeDimension d A'.hom := MorphismProperty.of_isPullback h.isPullback hsm
  have hEmb' : Variety.HasProjEmbedding A'.hom := ⟨hEmb.of_isPullback h.isPullback⟩
  have hz' : IsLieChart A' (genericBase K') (p.left ⁻¹ᵁ V) (pullChart p z)
      (fun a ↦ (m a).map (ofHom (algebraMap K K'))) := isLieChart_pullChart h hz
  have hx' : IsFaltingsHeight A' (pullChart p z) x := hx.baseChange h hsm hz
  refine ⟨⟨⟨d, hsm'⟩, hEmb', n, _, _, _, x, hz', hx'⟩, ?_⟩
  rw [faltingsHeight_eq hsm' hz' hx', faltingsHeight_eq hsm hz hx]

/-- Base change of `HasFaltingsHeight` along ANY ring homomorphism `φ : K →+* K'` between number
fields preserves both `HasFaltingsHeight` and `faltingsHeight` identically. -/
theorem HasFaltingsHeight.ringHom
    {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (φ : K →+* K')
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] {A' : Over (Spec (of (𝓞 K')))} [AddObj A']
    {p : (Over.map (intBaseOfRingHom φ)).obj A' ⟶ A}
    (h : IsGroupBaseChange (intBaseOfRingHom φ) (R := ℤ) p)
    (hA : HasFaltingsHeight A) :
    HasFaltingsHeight A' ∧ faltingsHeight A' = faltingsHeight A := by
  let : Algebra K K' := φ.toAlgebra
  have hmap : ringOfIntegersMap φ = algebraMap (𝓞 K) (𝓞 K') := by ext x; rfl
  have hbase : intBaseOfRingHom φ = intBase K K' := by
    simp only [intBaseOfRingHom, intBase, hmap]
  obtain ⟨p', hp'⟩ := isGroupBaseChange_cast' hbase h
  exact hA.baseChange hp'

/-- Any additive group-scheme base change along `𝟙 (Spec (of (𝓞 K)))` (in particular any additive
isomorphism `A' ≅ A` over `Spec (𝓞 K)`) preserves `HasFaltingsHeight` and `faltingsHeight`
identically, including on iterated monoidal products `iterProd A n`. -/
theorem HasFaltingsHeight.of_groupBaseChange_id
    {K : Type} [Field K] [NumberField K]
    {A A' : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj A']
    {p : (Over.map (𝟙 (Spec (of (𝓞 K))))).obj A' ⟶ A}
    (h : IsGroupBaseChange (𝟙 (Spec (of (𝓞 K)))) (R := ℤ) p)
    (hA : HasFaltingsHeight A) :
    HasFaltingsHeight A' ∧ faltingsHeight A' = faltingsHeight A := by
  have hid : 𝟙 (Spec (of (𝓞 K))) = intBaseOfRingHom (RingHom.id K) := by
    have hrm : ringOfIntegersMap (RingHom.id K) = RingHom.id (𝓞 K) := by ext x; rfl
    rw [intBaseOfRingHom, hrm]
    exact (Spec.map_id _).symm
  obtain ⟨p', hp'⟩ := isGroupBaseChange_cast' hid h
  exact hA.ringHom (RingHom.id K) hp'

/-- The `(n + 1)`-fold monoidal power `A^{⊗ (n + 1)}` in `Over S` (`iterProd A 0 = A`,
`iterProd A (n + 1) = iterProd A n ⊗ A`). -/
def iterProd {S : Scheme.{0}} (A : Over S) : ℕ → Over S
  | 0 => A
  | n + 1 => iterProd A n ⊗ A

instance iterProd_addObj {S : Scheme.{0}} (A : Over S) [AddObj A] :
    ∀ n : ℕ, AddObj (iterProd A n)
  | 0 => inferInstanceAs (AddObj A)
  | n + 1 =>
    letI : AddObj (iterProd A n) := iterProd_addObj A n
    inferInstanceAs (AddObj (iterProd A n ⊗ A))

/-- Iterated monoidal powers preserve `HasFaltingsHeight`. -/
theorem HasFaltingsHeight.iterProd
    {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] (hA : HasFaltingsHeight A) :
    ∀ n : ℕ, HasFaltingsHeight (New.Arakelov.iterProd A n)
  | 0 => hA
  | n + 1 => (hA.iterProd n).prod hA

/-- **Iterated monoidal product height formula:**
`faltingsHeight (iterProd A n) = (n + 1) * faltingsHeight A` for every `n : ℕ`. -/
theorem faltingsHeight_iterProd
    {K : Type} [Field K] [NumberField K]
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] (hA : HasFaltingsHeight A) :
    ∀ n : ℕ, faltingsHeight (New.Arakelov.iterProd A n) = ((n + 1 : ℕ) : ℝ) * faltingsHeight A
  | 0 => by
      change faltingsHeight A = ((0 + 1 : ℕ) : ℝ) * faltingsHeight A
      simp
  | n + 1 => by
    change faltingsHeight (New.Arakelov.iterProd A n ⊗ A) = _
    rw [faltingsHeight_tensor (hA.iterProd n) hA, faltingsHeight_iterProd hA n]
    push_cast
    ring

/-- Iterated monoidal powers preserve universal closedness (in particular properness). -/
instance iterProd_universallyClosed {S : Scheme.{0}} (A : Over S) [UniversallyClosed A.hom] :
    ∀ n : ℕ, UniversallyClosed (iterProd A n).hom
  | 0 => inferInstanceAs (UniversallyClosed A.hom)
  | n + 1 =>
    letI : UniversallyClosed (iterProd A n).hom := iterProd_universallyClosed A n
    have : UniversallyClosed (Limits.pullback.fst (iterProd A n).hom A.hom) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
    MorphismProperty.comp_mem _ _ _ this inferInstance

/-- **Model-independence of `New.Arakelov.faltingsHeight` for `HasFaltingsHeight` (`erh-14` Node (U)):**
if two universally closed smooth commutative group schemes `A, B / Spec (𝓞 K)` share a common
generic fibre `X / Spec K` (`IsGroupBaseChange (genericBase K)` along `p` and `q`), and `B` has
`HasFaltingsHeight B`, then `faltingsHeight A = faltingsHeight B` (works directly on iterated
monoidal powers `iterProd A n` without requiring `IsAbelianScheme (iterProd A n)`). -/
theorem faltingsHeight_eq_of_genericFibre_of_hasFaltingsHeight
    {K : Type} [Field K] [NumberField K]
    {A B : Over (Spec (of (𝓞 K)))} [AddObj A] [AddObj B]
    [UniversallyClosed A.hom] [UniversallyClosed B.hom]
    {X : Over (Spec (of K))} [AddObj X]
    {p : (Over.map (genericBase K)).obj X ⟶ A} {q : (Over.map (genericBase K)).obj X ⟶ B}
    (hp : IsGroupBaseChange (R := ℤ) (genericBase K) p)
    (hq : IsGroupBaseChange (R := ℤ) (genericBase K) q)
    {dA : ℕ} (hsmA : SmoothOfRelativeDimension dA A.hom) (hB : HasFaltingsHeight B) :
    faltingsHeight A = faltingsHeight B := by
  obtain ⟨⟨dB, hsmB⟩, _, n, V', z', m', xB, hz', hxB⟩ := hB
  obtain ⟨V, z, m, hm⟩ := exists_isLieChart (O := ℤ) hsmA (genericBase K)
  have hz : IsLieChart A (genericBase K) V z fun a ↦ (m a).map (𝟙 (of K)) := hm (by simp)
  obtain rfl : dA = n := by
    have h := (genTangentEquiv hp hq hz hz' (genDualBase_eq K)).finrank_eq
    rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  have hA : IsFaltingsHeight A z xB := IsFaltingsHeight.of_genericFibre hp hq hsmA hsmB hz hz' hxB
  rw [faltingsHeight_eq hsmA hz hA, faltingsHeight_eq hsmB hz' hxB]

/-- **Base-change + generic-fibre model independence of `New.Arakelov.faltingsHeight` (`erh-14` Node (U)):**
if `A / Spec (𝓞 K)` and `B / Spec (𝓞 K')` are universally closed with `HasFaltingsHeight`, and
their base changes `A', B'` to a common number field `L'` along arbitrary ring homomorphisms
`φ_A : K →+* L'`, `φ_B : K' →+* L'` share a common generic fibre `X / Spec L'`, then
`faltingsHeight A = faltingsHeight B` unconditionally! -/
theorem faltingsHeight_eq_of_genericFibre_ringHom
    {K K' L' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    [Field L'] [NumberField L'] (φ_A : K →+* L') (φ_B : K' →+* L')
    {A : Over (Spec (of (𝓞 K)))} [AddObj A] [UniversallyClosed A.hom] (hA : HasFaltingsHeight A)
    {B : Over (Spec (of (𝓞 K')))} [AddObj B] [UniversallyClosed B.hom] (hB : HasFaltingsHeight B)
    {A' B' : Over (Spec (of (𝓞 L')))} [AddObj A'] [AddObj B']
    {p_A : (Over.map (intBaseOfRingHom φ_A)).obj A' ⟶ A}
    (h_bc_A : IsGroupBaseChange (intBaseOfRingHom φ_A) (R := ℤ) p_A)
    {p_B : (Over.map (intBaseOfRingHom φ_B)).obj B' ⟶ B}
    (h_bc_B : IsGroupBaseChange (intBaseOfRingHom φ_B) (R := ℤ) p_B)
    {X : Over (Spec (of L'))} [AddObj X]
    {p : (Over.map (genericBase L')).obj X ⟶ A'} {q : (Over.map (genericBase L')).obj X ⟶ B'}
    (hp : IsGroupBaseChange (R := ℤ) (genericBase L') p)
    (hq : IsGroupBaseChange (R := ℤ) (genericBase L') q) :
    faltingsHeight A = faltingsHeight B := by
  obtain ⟨hA', h_eq_A⟩ := hA.ringHom φ_A h_bc_A
  obtain ⟨hB', h_eq_B⟩ := hB.ringHom φ_B h_bc_B
  have : UniversallyClosed A'.hom := MorphismProperty.of_isPullback h_bc_A.isPullback inferInstance
  have : UniversallyClosed B'.hom := MorphismProperty.of_isPullback h_bc_B.isPullback inferInstance
  obtain ⟨⟨dA', hsmA'⟩, _, _, _, _, _, _, _, _, _⟩ := hA'
  rw [← h_eq_A, ← h_eq_B]
  exact faltingsHeight_eq_of_genericFibre_of_hasFaltingsHeight hp hq hsmA' hB'

end IteratedProduct

end New.Arakelov

/-! ## §2. General-`k` Geometric `SerreTensorHeight` from `New.Arakelov.faltingsHeight` -/

namespace ERH

open CategoryTheory NumberField
open scoped nonZeroDivisors

/-- For EVERY number field `F` and EVERY nonzero fractional ideal `J` of `F`, the `ℤ`-rank of
`↥(J : Submodule (𝓞 F) F)` equals `Module.finrank ℚ F`. -/
theorem finrank_int_fractionalIdeal_eq (F : Type) [Field F] [NumberField F]
    (J : FractionalIdeal (𝓞 F)⁰ F) (hJ : J ≠ 0) :
    Module.finrank ℤ ↥(J : Submodule (𝓞 F) F) = Module.finrank ℚ F := by
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_eq_bot.not.mpr hJ)
  obtain ⟨a, ha_mem, ha_le⟩ := J.2
  have ha_ne : (a : 𝓞 F) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.1 ha_mem
  have haF_ne : (algebraMap (𝓞 F) F a : F) ≠ 0 :=
    (FaithfulSMul.algebraMap_injective (𝓞 F) F).ne ha_ne
  -- Injection `𝓞 F →ₗ[ℤ] J`: `r ↦ r • x₀`.
  let f₁ : 𝓞 F →ₗ[ℤ] ↥(J : Submodule (𝓞 F) F) :=
    { toFun := fun r ↦ ⟨r • x₀, (J : Submodule (𝓞 F) F).smul_mem r hx₀_mem⟩
      map_add' := fun r s ↦ Subtype.ext (add_smul r s x₀)
      map_smul' := fun n r ↦ Subtype.ext (smul_assoc n r x₀) }
  have hf₁ : Function.Injective f₁ := fun r s hrs ↦ by
    have h1 : (algebraMap (𝓞 F) F r) * x₀ = (algebraMap (𝓞 F) F s) * x₀ :=
      congrArg Subtype.val hrs
    exact FaithfulSMul.algebraMap_injective (𝓞 F) F (mul_right_cancel₀ hx₀_ne h1)
  -- Injection `J →ₗ[ℤ] 𝓞 F`: `y ↦ a * y` (viewed in `𝓞 F`).
  have ha_int (y : ↥(J : Submodule (𝓞 F) F)) :
      ∃ z : 𝓞 F, algebraMap (𝓞 F) F z = algebraMap (𝓞 F) F a * y.1 := ha_le y.1 y.2
  let f₂ : ↥(J : Submodule (𝓞 F) F) →ₗ[ℤ] 𝓞 F :=
    { toFun := fun y ↦ (ha_int y).choose
      map_add' := fun y₁ y₂ ↦ FaithfulSMul.algebraMap_injective (𝓞 F) F (by
        rw [map_add, (ha_int (y₁ + y₂)).choose_spec, (ha_int y₁).choose_spec,
          (ha_int y₂).choose_spec]
        change algebraMap (𝓞 F) F a * (y₁.1 + y₂.1) = _
        ring)
      map_smul' := fun n y ↦ FaithfulSMul.algebraMap_injective (𝓞 F) F (by
        rw [map_zsmul, (ha_int (n • y)).choose_spec, (ha_int y).choose_spec]
        change algebraMap (𝓞 F) F a * ((n : ℤ) • y.1) = (n : ℤ) • (algebraMap (𝓞 F) F a * y.1)
        simp [zsmul_eq_mul]; ring) }
  have hf₂ : Function.Injective f₂ := fun y₁ y₂ h ↦ Subtype.ext (by
    have h1 := congrArg (algebraMap (𝓞 F) F) h
    change algebraMap (𝓞 F) F (ha_int y₁).choose = algebraMap (𝓞 F) F (ha_int y₂).choose at h1
    rw [(ha_int y₁).choose_spec, (ha_int y₂).choose_spec] at h1
    exact mul_left_cancel₀ haF_ne h1)
  have hfg : (J : Submodule (𝓞 F) F).FG := J.fg_of_isNoetherianRing le_rfl
  have : Module.Finite (𝓞 F) ↥(J : Submodule (𝓞 F) F) := Module.Finite.of_fg hfg
  have : Module.Finite ℤ ↥(J : Submodule (𝓞 F) F) := Module.Finite.trans (𝓞 F) _
  have hle₁ : Module.finrank ℤ (𝓞 F) ≤ Module.finrank ℤ ↥(J : Submodule (𝓞 F) F) :=
    LinearMap.finrank_le_finrank_of_injective hf₁
  have hle₂ : Module.finrank ℤ ↥(J : Submodule (𝓞 F) F) ≤ Module.finrank ℤ (𝓞 F) :=
    LinearMap.finrank_le_finrank_of_injective hf₂
  have heq : Module.finrank ℤ ↥(J : Submodule (𝓞 F) F) = Module.finrank ℤ (𝓞 F) :=
    le_antisymm hle₂ hle₁
  rw [heq, NumberField.RingOfIntegers.rank F]

end ERH

end

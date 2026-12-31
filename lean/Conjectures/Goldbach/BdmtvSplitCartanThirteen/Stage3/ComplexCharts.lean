import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi

-- SPDX-License-Identifier: Apache-2.0

section MergedPart0

/-!
# Stage 3 (Complex Torus Lattice Index): Surjectivity and Kernel Cardinality of Integer Endomorphisms

Proves the pure Euclidean / `ZLattice` theorem for any complex-3D torus quotient
`exp : (Fin 3 → ℂ) →+ G` with discrete kernel `Λ` and bounded covering radius `R`:
any integer `3 × 3` matrix `M` with `M.det ≠ 0` inducing an endomorphism `φ : G →+ G`
(`φ (exp v) = exp (M *ᵥ v)`) is **surjective**, and its kernel has exact cardinality
`Nat.card φ.ker = M.det.natAbs ^ 2` (in particular, `49` when `M.det = -7`).

Requires ZERO topology on `G`, ZERO Riemann surfaces, and ZERO homology.
-/

open Submodule Module Matrix
open scoped Classical

namespace BdmtvSplitCartan13.Stage3

abbrev C3 := Fin 3 → ℂ
abbrev R6 := Fin 3 ⊕ Fin 3 → ℝ

/-- Real/imaginary coordinate equivalence `(Fin 3 → ℂ) ≃ₗ[ℝ] (Fin 3 ⊕ Fin 3 → ℝ)`. -/
noncomputable def c3EquivR6 : C3 ≃ₗ[ℝ] R6 where
  toFun v := Sum.elim (fun i => (v i).re) (fun i => (v i).im)
  invFun w i := ⟨w (Sum.inl i), w (Sum.inr i)⟩
  map_add' v₁ v₂ := by
    ext x; cases x <;> simp
  map_smul' r v := by
    ext x; cases x <;> simp
  left_inv v := by
    ext i; simp
  right_inv w := by
    ext x; cases x <;> simp

/-- Action of an integer `3 × 3` matrix `M` on `ℂ³` as an `ℝ`-linear map. -/
noncomputable def matLinC3 (M : Matrix (Fin 3) (Fin 3) ℤ) : C3 →ₗ[ℝ] C3 :=
  (Matrix.mulVecLin (M.map (Int.castRingHom ℂ))).restrictScalars ℝ

lemma matLinC3_apply (M : Matrix (Fin 3) (Fin 3) ℤ) (v : C3) :
    matLinC3 M v = (M.map (Int.castRingHom ℂ)) *ᵥ v := rfl

/-- Under `c3EquivR6`, `matLinC3 M` becomes the block-diagonal `6 × 6` real matrix `diag(M, M)`. -/
lemma matLinC3_toMatrix_r6 (M : Matrix (Fin 3) (Fin 3) ℤ) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3 ⊕ Fin 3)) (Pi.basisFun ℝ (Fin 3 ⊕ Fin 3))
      (c3EquivR6.toLinearMap.comp ((matLinC3 M).comp c3EquivR6.symm.toLinearMap)) =
    Matrix.fromBlocks (M.map (Int.castRingHom ℝ)) 0 0 (M.map (Int.castRingHom ℝ)) := by
  ext x y
  rw [LinearMap.toMatrix_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Pi.basisFun_apply, Pi.basisFun_repr]
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      simp only [c3EquivR6, matLinC3, LinearMap.coe_restrictScalars, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_mk, Sum.elim_inl,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.fromBlocks_apply₁₁, Complex.re_sum]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    | inr j =>
      simp only [c3EquivR6, matLinC3, LinearMap.coe_restrictScalars, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_mk, Sum.elim_inl,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Complex.re_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
  | inr i =>
    cases y with
    | inl j =>
      simp only [c3EquivR6, matLinC3, LinearMap.coe_restrictScalars, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_mk, Sum.elim_inr,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Complex.im_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    | inr j =>
      simp only [c3EquivR6, matLinC3, LinearMap.coe_restrictScalars, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_mk, Sum.elim_inr,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
        Int.coe_castRingHom, Matrix.fromBlocks_apply₂₂, Complex.im_sum]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ j) h

/-- The real determinant of the conjugated `ℝ⁶`-endomorphism equals `(M.det : ℝ) ^ 2`. -/
theorem linearMap_det_matLinR6 (M : Matrix (Fin 3) (Fin 3) ℤ) :
    LinearMap.det
      (c3EquivR6.toLinearMap.comp ((matLinC3 M).comp c3EquivR6.symm.toLinearMap)) =
    (M.det : ℝ) ^ 2 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3 ⊕ Fin 3)), matLinC3_toMatrix_r6,
    Matrix.det_fromBlocks_zero₁₂, sq]
  have hdet : (M.map (Int.castRingHom ℝ)).det = (M.det : ℝ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) M).symm
  rw [hdet]

/-- The real determinant of `matLinC3 M` on `ℂ³` equals `(M.det : ℝ) ^ 2`. -/
theorem linearMap_det_matLinC3 (M : Matrix (Fin 3) (Fin 3) ℤ) :
    LinearMap.det (matLinC3 M) = (M.det : ℝ) ^ 2 := by
  rw [← linearMap_det_matLinR6 M, ← LinearMap.det_conj (matLinC3 M) c3EquivR6]

/-- When `M.det ≠ 0`, `matLinC3 M` is a linear automorphism of `ℂ³`. -/
theorem matLinC3_bijective {M : Matrix (Fin 3) (Fin 3) ℤ} (hdet : M.det ≠ 0) :
    Function.Bijective (matLinC3 M) := by
  let MC : Matrix (Fin 3) (Fin 3) ℂ := M.map (Int.castRingHom ℂ)
  have hdetC : IsUnit MC.det := by
    rw [isUnit_iff_ne_zero]
    have h1 : MC.det = (M.det : ℂ) := by
      simpa [MC] using (RingHom.map_det (Int.castRingHom ℂ) M).symm
    rw [h1]
    exact Int.cast_ne_zero.mpr hdet
  constructor
  · intro v₁ v₂ h
    have h' : MC *ᵥ v₁ = MC *ᵥ v₂ := h
    have hmul := congrArg (MC⁻¹ *ᵥ ·) h'
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetC] using hmul
  · intro w
    refine ⟨MC⁻¹ *ᵥ w, ?_⟩
    change MC *ᵥ (MC⁻¹ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetC, Matrix.one_mulVec]

/-- A subgroup of a normed group with positive minimum nonzero norm has the discrete topology. -/
lemma discreteTopology_of_norm_gap {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (hdisc : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ L, ‖v‖ < δ → v = 0) :
    DiscreteTopology L := by
  obtain ⟨δ, hδ, hgap⟩ := hdisc
  rw [discreteTopology_iff_isOpen_singleton_zero]
  rw [Metric.isOpen_singleton_iff]
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hnorm : ‖(x : E)‖ < δ := by
    simpa [Subtype.dist_eq, dist_zero_right] using hx
  exact Subtype.ext (hgap x.1 x.2 hnorm)

/-- If every element of `G` has an `exp`-preimage in `ℝ⁶` of norm `≤ R`, then `ker(exp)`
spans `ℝ⁶` over `ℝ`. -/
lemma span_real_ker_eq_top_r6 {G : Type*} [AddCommGroup G] (exp : R6 →+ G)
    (hcov : ∃ R : ℝ, 0 ≤ R ∧ ∀ x : G, ∃ v : R6, ‖v‖ ≤ R ∧ exp v = x) :
    Submodule.span ℝ ((exp.ker.toIntSubmodule : Submodule ℤ R6) : Set R6) = ⊤ := by
  obtain ⟨R, hR, hcover⟩ := hcov
  set S : Submodule ℝ R6 := Submodule.span ℝ ((exp.ker.toIntSubmodule : Submodule ℤ R6) : Set R6)
  by_contra hne
  obtain ⟨T, hcompl⟩ := Submodule.exists_isCompl S
  have hT_ne : T ≠ ⊥ := by
    intro hbot
    exact hne (by simpa [hbot] using hcompl.sup_eq_top)
  obtain ⟨u, huT, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT_ne
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3 ⊕ Fin 3, u i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu_ne (funext hall)
  let pST : (S × T) ≃ₗ[ℝ] R6 := Submodule.prodEquivOfIsCompl S T hcompl
  let φ : R6 →ₗ[ℝ] ℝ :=
    ((u i₀)⁻¹ • LinearMap.proj i₀).comp
      (T.subtype.comp ((LinearMap.snd ℝ S T).comp pST.symm.toLinearMap))
  have hφ_S : ∀ s ∈ S, φ s = 0 := by
    intro s hs
    have hsymm : pST.symm s = (⟨s, hs⟩, 0) := by
      apply pST.injective
      rw [pST.apply_symm_apply]
      change s = s + 0
      simp
    simp [φ, hsymm]
  have hφ_u : φ u = 1 := by
    have hsymm : pST.symm u = (0, ⟨u, huT⟩) := by
      apply pST.injective
      rw [pST.apply_symm_apply]
      change u = 0 + u
      simp
    simp [φ, hsymm, inv_mul_cancel₀ hi₀]
  let M : ℝ := ∑ x : Fin 3 ⊕ Fin 3, |φ (Pi.single x 1)|
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hφ_le : ∀ v : R6, |φ v| ≤ M * ‖v‖ := by
    intro v
    have hv : v = ∑ x : Fin 3 ⊕ Fin 3, v x • Pi.single x (1 : ℝ) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    calc |∑ x : Fin 3 ⊕ Fin 3, φ (v x • Pi.single x 1)|
        ≤ ∑ x : Fin 3 ⊕ Fin 3, |φ (v x • Pi.single x 1)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : Fin 3 ⊕ Fin 3, |v x| * |φ (Pi.single x 1)| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [map_smul, smul_eq_mul, abs_mul]
      _ ≤ ∑ x : Fin 3 ⊕ Fin 3, ‖v‖ * |φ (Pi.single x 1)| := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using norm_le_pi_norm v x
      _ = M * ‖v‖ := by
          rw [← Finset.mul_sum, mul_comm]
  let c : ℝ := M * R + 1
  obtain ⟨v, hv_le, hv_exp⟩ := hcover (exp (c • u))
  have hker : c • u - v ∈ exp.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hv_exp, sub_self]
  have hmemS : c • u - v ∈ S := Submodule.subset_span hker
  have h0 : φ (c • u - v) = 0 := hφ_S _ hmemS
  rw [map_sub, map_smul, smul_eq_mul, hφ_u, mul_one] at h0
  have hcv : c = φ v := sub_eq_zero.mp h0
  have hle : c ≤ M * R := by
    calc c = φ v := hcv
      _ ≤ |φ v| := le_abs_self _
      _ ≤ M * ‖v‖ := hφ_le v
      _ ≤ M * R := mul_le_mul_of_nonneg_left hv_le hM_nonneg
  linarith

lemma norm_c3EquivR6_le (v : C3) : ‖c3EquivR6 v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro x
  cases x with
  | inl i =>
    have h1 : |(v i).re| ≤ ‖v i‖ := Complex.abs_re_le_norm (v i)
    have h2 : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
    simpa [c3EquivR6, Real.norm_eq_abs] using h1.trans h2
  | inr i =>
    have h1 : |(v i).im| ≤ ‖v i‖ := Complex.abs_im_le_norm (v i)
    have h2 : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
    simpa [c3EquivR6, Real.norm_eq_abs] using h1.trans h2

lemma norm_c3EquivR6_symm_le (w : R6) : ‖c3EquivR6.symm w‖ ≤ 2 * ‖w‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 : ‖(c3EquivR6.symm w) i‖ ≤ |w (Sum.inl i)| + |w (Sum.inr i)| := by
    have h := Complex.norm_le_abs_re_add_abs_im ((c3EquivR6.symm w) i)
    simpa [c3EquivR6] using h
  have hre : |w (Sum.inl i)| ≤ ‖w‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm w (Sum.inl i)
  have him : |w (Sum.inr i)| ≤ ‖w‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm w (Sum.inr i)
  linarith

/-- Main Complex-Torus Endomorphism Theorem:
For any additive group `G`, any homomorphism `exp : ℂ³ →+ G` with discrete kernel and bounded
covering radius `R`, and any integer `3 × 3` matrix `M` with `M.det ≠ 0` inducing `φ : G →+ G`
via `φ (exp v) = exp (M *ᵥ v)`:
1. `φ` is surjective.
2. `Nat.card φ.ker = M.det.natAbs ^ 2`. -/
theorem complex_torus_endomorphism_surj_and_ker_card
    {G : Type*} [AddCommGroup G] (exp : C3 →+ G)
    (hdisc : ∃ δ : ℝ, 0 < δ ∧ ∀ v : C3, exp v = 0 → ‖v‖ < δ → v = 0)
    (hcov : ∃ R : ℝ, 0 ≤ R ∧ ∀ x : G, ∃ v : C3, ‖v‖ ≤ R ∧ exp v = x)
    (M : Matrix (Fin 3) (Fin 3) ℤ) (hdet : M.det ≠ 0)
    (φ : G →+ G) (hφ : ∀ v : C3, φ (exp v) = exp (matLinC3 M v)) :
    Function.Surjective φ ∧ Nat.card φ.ker = M.det.natAbs ^ 2 := by
  let exp6 : R6 →+ G := exp.comp c3EquivR6.symm.toLinearMap.toAddMonoidHom
  let mat6 : R6 →ₗ[ℝ] R6 :=
    c3EquivR6.toLinearMap.comp ((matLinC3 M).comp c3EquivR6.symm.toLinearMap)
  have hφ6 : ∀ w : R6, φ (exp6 w) = exp6 (mat6 w) := by
    intro w
    change φ (exp (c3EquivR6.symm w)) = exp (c3EquivR6.symm (c3EquivR6 (matLinC3 M (c3EquivR6.symm w))))
    rw [c3EquivR6.symm_apply_apply]
    exact hφ (c3EquivR6.symm w)
  have hdisc6 : ∃ δ' : ℝ, 0 < δ' ∧ ∀ w : R6, exp6 w = 0 → ‖w‖ < δ' → w = 0 := by
    obtain ⟨δ, hδ, hgap⟩ := hdisc
    refine ⟨δ / 2, by positivity, fun w hw hlt => ?_⟩
    have hnorm : ‖c3EquivR6.symm w‖ < δ := (norm_c3EquivR6_symm_le w).trans_lt (by linarith)
    have h0 : c3EquivR6.symm w = 0 := hgap _ hw hnorm
    have h1 := congrArg c3EquivR6 h0
    simpa using h1
  have hcov6 : ∃ R : ℝ, 0 ≤ R ∧ ∀ x : G, ∃ w : R6, ‖w‖ ≤ R ∧ exp6 w = x := by
    obtain ⟨R, hR, hcover⟩ := hcov
    refine ⟨R, hR, fun x => ?_⟩
    obtain ⟨v, hv_le, hv_exp⟩ := hcover x
    refine ⟨c3EquivR6 v, (norm_c3EquivR6_le v).trans hv_le, ?_⟩
    change exp (c3EquivR6.symm (c3EquivR6 v)) = x
    rw [c3EquivR6.symm_apply_apply]
    exact hv_exp
  have hexp6_surj : Function.Surjective exp6 := fun x => by
    obtain ⟨R, -, hcover⟩ := hcov6
    obtain ⟨w, -, hw⟩ := hcover x
    exact ⟨w, hw⟩
  have hM_bij : Function.Bijective (matLinC3 M) := matLinC3_bijective hdet
  have hmat6_bij : Function.Bijective mat6 :=
    c3EquivR6.bijective.comp (hM_bij.comp c3EquivR6.symm.bijective)
  have hφ_surj : Function.Surjective φ := fun y => by
    obtain ⟨w, rfl⟩ := hexp6_surj y
    obtain ⟨v, rfl⟩ := hmat6_bij.2 w
    exact ⟨exp6 v, hφ6 v⟩
  refine ⟨hφ_surj, ?_⟩
  -- Build the ℤ-lattice Λ = ker(exp6) ⊂ R6 and its sublattice L₁ = mat6(Λ) ≤ Λ
  let Λ : Submodule ℤ R6 := exp6.ker.toIntSubmodule
  have hΛ_disc : DiscreteTopology Λ := discreteTopology_of_norm_gap Λ hdisc6
  have hΛ_lat : IsZLattice ℝ Λ := ⟨span_real_ker_eq_top_r6 exp6 hcov6⟩
  have hM_mem : ∀ v ∈ Λ, mat6 v ∈ Λ := by
    intro v hv
    change exp6 (mat6 v) = 0
    rw [← hφ6 v, show exp6 v = 0 from hv, map_zero]
  let mat6Λ : Λ →ₗ[ℤ] Λ :=
    { toFun := fun v => ⟨mat6 v.1, hM_mem v.1 v.2⟩
      map_add' := fun x y => Subtype.ext (map_add mat6 x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_zsmul mat6 c x.1) }
  let N : Submodule ℤ Λ := LinearMap.range mat6Λ
  let eZ : Λ ≃ₗ[ℤ] N := LinearEquiv.ofBijective (mat6Λ.rangeRestrict) ⟨
    fun x y hxy => Subtype.ext (hmat6_bij.1 (congrArg (fun z : N => z.1.1) hxy)),
    LinearMap.surjective_rangeRestrict mat6Λ⟩
  let b₂ := IsZLattice.basis Λ
  have : Module.Free ℤ Λ := Module.Free.of_basis b₂
  have : Module.Finite ℤ Λ := Module.Finite.of_basis b₂
  have hcardN : (LinearMap.det mat6Λ).natAbs = Nat.card (Λ ⧸ N) := by
    have h := Submodule.natAbs_det_equiv N eZ
    rw [← h]
    congr 2
  let bR := b₂.ofZLatticeBasis ℝ
  have hmat_eq : (LinearMap.toMatrix b₂ b₂ mat6Λ).map (Int.castRingHom ℝ) =
      LinearMap.toMatrix bR bR mat6 := by
    ext i j
    rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Int.coe_castRingHom]
    have harg : mat6 (bR j) = (mat6Λ (b₂ j)).1 := by
      change mat6 ((b₂.ofZLatticeBasis ℝ) j) = mat6 (b₂ j).1
      rw [Basis.ofZLatticeBasis_apply]
    rw [harg]
    exact (Basis.ofZLatticeBasis_repr_apply ℝ Λ b₂ (mat6Λ (b₂ j)) i).symm
  have hdet_int : LinearMap.det mat6Λ = M.det ^ 2 := by
    have hmapdet : ((LinearMap.toMatrix b₂ b₂ mat6Λ).map (Int.castRingHom ℝ)).det =
        (((LinearMap.toMatrix b₂ b₂ mat6Λ).det : ℤ) : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) (LinearMap.toMatrix b₂ b₂ mat6Λ)).symm
    have hR : ((LinearMap.det mat6Λ : ℤ) : ℝ) = ((M.det ^ 2 : ℤ) : ℝ) := by
      rw [← LinearMap.det_toMatrix b₂, ← hmapdet, hmat_eq,
        LinearMap.det_toMatrix, linearMap_det_matLinR6]
      push_cast; rfl
    exact_mod_cast hR
  have hcard_val : Nat.card (Λ ⧸ N) = M.det.natAbs ^ 2 := by
    rw [← hcardN, hdet_int, Int.natAbs_pow]
  let ψ : Λ →+ φ.ker :=
    { toFun := fun w => ⟨exp6 ((LinearEquiv.ofBijective mat6 hmat6_bij).symm w.1), by
        change φ (exp6 _) = 0
        rw [hφ6]
        have heq : mat6 ((LinearEquiv.ofBijective mat6 hmat6_bij).symm w.1) = w.1 :=
          (LinearEquiv.ofBijective mat6 hmat6_bij).apply_symm_apply w.1
        rw [heq]
        exact w.2⟩
      map_zero' := by
        apply Subtype.ext; simp
      map_add' := fun x y => by
        apply Subtype.ext; simp [map_add] }
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨g, hg⟩
    obtain ⟨v, rfl⟩ := hexp6_surj g
    have hMv : mat6 v ∈ Λ := by
      change exp6 (mat6 v) = 0
      rw [← hφ6 v]
      exact hg
    refine ⟨⟨mat6 v, hMv⟩, Subtype.ext ?_⟩
    change exp6 ((LinearEquiv.ofBijective mat6 hmat6_bij).symm (mat6 v)) = exp6 v
    have heq : (LinearEquiv.ofBijective mat6 hmat6_bij).symm (mat6 v) = v :=
      (LinearEquiv.ofBijective mat6 hmat6_bij).symm_apply_apply v
    rw [heq]
  have hψ_ker : ψ.ker = N.toAddSubgroup := by
    ext ⟨w, hw⟩
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, N, LinearMap.mem_range,
      Subtype.ext_iff, ZeroMemClass.coe_zero]
    constructor
    · intro h0
      set v := (LinearEquiv.ofBijective mat6 hmat6_bij).symm w
      have hvΛ : v ∈ Λ := h0
      have hMv : mat6 v = w :=
        (LinearEquiv.ofBijective mat6 hmat6_bij).apply_symm_apply w
      exact ⟨⟨v, hvΛ⟩, hMv⟩
    · rintro ⟨⟨v, hv⟩, hMv⟩
      change exp6 ((LinearEquiv.ofBijective mat6 hmat6_bij).symm w) = 0
      have heq : (LinearEquiv.ofBijective mat6 hmat6_bij).symm w = v := by
        rw [← hMv]
        exact (LinearEquiv.ofBijective mat6 hmat6_bij).symm_apply_apply v
      rw [heq]
      exact hv
  have hquot_equiv : (Λ ⧸ N) ≃+ φ.ker :=
    (QuotientAddGroup.quotientAddEquivOfEq hψ_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)
  rw [← Nat.card_congr hquot_equiv.toEquiv]
  exact hcard_val

end BdmtvSplitCartan13.Stage3

end MergedPart0

section MergedPart1

/-!
# Stage 3 (Complex Residue Theorem on `ℙ¹_ℂ` and Formal Laurent Trace-Residue Formulas)

Self-contained algebraic residue engine over `ℂ`:
1. Laurent expansion embeddings `laurentAt a : RatFunc ℂ →+* LaurentSeries ℂ` (at any `a : ℂ`)
   and `laurentAtInf : RatFunc ℂ →+* LaurentSeries ℂ` (at `∞` via `X ↦ T⁻¹`).
2. `resRatFunc a f` and `resRatFuncInf f`, and the **Global Residue Theorem on `ℙ¹_ℂ`**:
   for every `f : RatFunc ℂ` and every finite set `S : Finset ℂ` containing the roots of `f.denom`,
   `(∑ a ∈ S, resRatFunc a f) + resRatFuncInf f = 0`.
3. Formal Laurent ramified embedding `t ↦ u^e` (`e ≥ 1`), its trace `laurentPowTrace`,
   and the exact finite and infinite trace-residue formulas:
   - `(laurentPowTrace e he f).coeff (-1) = (f * single (e - 1) e).coeff (-1)`
   - `-((laurentPowTrace e he f).coeff 1) = (f * single (-e - 1) (-e)).coeff (-1)`.
4. Logarithmic derivative residue formula: for `f ≠ 0` in `LaurentSeries ℂ`,
   `(derivative f / f).coeff (-1) = f.order`.
-/

open Polynomial
open scoped Classical

namespace BdmtvSplitCartan13.Stage3

/-! ## 0. Basic LaurentSeries Coefficient Helpers -/

private lemma coeff_single_mul (b : ℤ) (r : ℂ) (x : LaurentSeries ℂ) (m : ℤ) :
    (HahnSeries.single b r * x).coeff m = r * x.coeff (m - b) := by
  have hm : m = (m - b) + b := by omega
  conv_lhs => rw [hm, mul_comm]
  rw [HahnSeries.coeff_mul_single_add, mul_comm]

private lemma untop_orderTop_eq_order {f : LaurentSeries ℂ} (hf : f ≠ 0) :
    f.orderTop.untop (HahnSeries.orderTop_ne_top.mpr hf) = f.order := by
  simp only [HahnSeries.orderTop, HahnSeries.order, dite_eq_right (fun h => absurd h hf)]
  rfl

private lemma coeff_order_ne_zero {f : LaurentSeries ℂ} (hf : f ≠ 0) :
    f.coeff f.order ≠ 0 := by
  simp only [HahnSeries.order, dite_eq_right (fun h => absurd h hf)]
  exact f.isPWO_support.isWF.min_mem (HahnSeries.support_nonempty_iff.mpr hf)

private lemma single_pow_one (n : ℕ) :
    (HahnSeries.single (1 : ℤ) (1 : ℂ)) ^ n = HahnSeries.single (n : ℤ) 1 := by
  induction n with
  | zero => simp [HahnSeries.single_zero_one]
  | succ k ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
    push_cast
    rfl

private lemma single_pow_neg_one (n : ℕ) :
    (HahnSeries.single (-1 : ℤ) (1 : ℂ)) ^ n = HahnSeries.single (-(n : ℤ)) 1 := by
  induction n with
  | zero => simp [HahnSeries.single_zero_one]
  | succ k ih =>
    rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
    congr 1
    push_cast
    ring

/-! ## 1. Laurent Expansions of Rational Functions at `a ∈ ℂ` and at `∞` -/

/-- Ring hom `ℂ[X] →+* LaurentSeries ℂ` sending `X ↦ a + T` (expansion around `a ∈ ℂ`). -/
noncomputable def polyToLaurentAt (a : ℂ) : ℂ[X] →+* LaurentSeries ℂ :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.C a + HahnSeries.single 1 1)

/-- Ring hom `ℂ[X] →+* LaurentSeries ℂ` sending `X ↦ T⁻¹` (expansion around `∞`). -/
noncomputable def polyToLaurentInf : ℂ[X] →+* LaurentSeries ℂ :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1 : ℤ) 1)

private lemma polyToLaurentAt_comp_shift (a : ℂ) (p : ℂ[X]) :
    polyToLaurentAt a p =
      Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (1 : ℤ) 1) (p.comp (X + C a)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Polynomial.add_comp, map_add, ihp, ihq]
  | monomial n c =>
    rw [Polynomial.monomial_comp, map_mul, map_pow]
    simp only [polyToLaurentAt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [add_comm (HahnSeries.single 1 1) (HahnSeries.C a)]

private lemma eval₂_single_one_coeff (q : ℂ[X]) (m : ℤ) :
    (Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (1 : ℤ) 1) q).coeff m =
      if 0 ≤ m then q.coeff m.toNat else 0 := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, HahnSeries.coeff_add, ihp, ihq, Polynomial.coeff_add]
    split_ifs <;> ring
  | monomial n c =>
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, single_pow_one]
    have hmul : HahnSeries.C c * HahnSeries.single (n : ℤ) (1 : ℂ) = HahnSeries.single (n : ℤ) c := by
      rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    rw [hmul, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    by_cases hm : 0 ≤ m
    · lift m to ℕ using hm
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, Nat.cast_inj]
      by_cases h : m = n <;> simp [h]
    · have hne : m ≠ (n : ℤ) := by omega
      simp [hm, hne]

lemma polyToLaurentAt_coeff (a : ℂ) (p : ℂ[X]) (m : ℤ) :
    (polyToLaurentAt a p).coeff m = if 0 ≤ m then (p.comp (X + C a)).coeff m.toNat else 0 := by
  rw [polyToLaurentAt_comp_shift, eval₂_single_one_coeff]

lemma polyToLaurentAt_injective (a : ℂ) : Function.Injective (polyToLaurentAt a) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have hcomp0 : p.comp (X + C a) = 0 := by
    ext n
    have h := congrArg (fun s : LaurentSeries ℂ => s.coeff (n : ℤ)) hp
    rw [polyToLaurentAt_coeff] at h
    simpa using h
  have hback : p = (p.comp (X + C a)).comp (X - C a) := by
    rw [Polynomial.comp_assoc]
    simp
  rw [hback, hcomp0, Polynomial.zero_comp]

lemma polyToLaurentInf_coeff (p : ℂ[X]) (m : ℤ) :
    (polyToLaurentInf p).coeff m = if m ≤ 0 then p.coeff (-m).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, HahnSeries.coeff_add, ihp, ihq, Polynomial.coeff_add]
    split_ifs <;> ring
  | monomial n c =>
    simp only [polyToLaurentInf, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      single_pow_neg_one]
    have hmul : HahnSeries.C c * HahnSeries.single (-(n : ℤ)) (1 : ℂ) =
        HahnSeries.single (-(n : ℤ)) c := by
      rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    rw [hmul, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    by_cases hm : m ≤ 0
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, -m = (k : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
      have hm_eq : m = -(k : ℤ) := by omega
      subst hm_eq
      simp only [Left.neg_nonpos_iff, Int.natCast_nonneg, ↓reduceIte, neg_neg, Int.toNat_natCast,
        neg_inj, Nat.cast_inj]
      by_cases h : k = n <;> simp [h]
    · have hne : m ≠ -(n : ℤ) := by omega
      simp [hm, hne]

lemma polyToLaurentInf_injective : Function.Injective polyToLaurentInf := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext n
  have h := congrArg (fun s : LaurentSeries ℂ => s.coeff (-(n : ℤ))) hp
  rw [polyToLaurentInf_coeff] at h
  simpa using h

/-- Laurent expansion embedding `RatFunc ℂ →+* LaurentSeries ℂ` at a finite point `a ∈ ℂ`. -/
noncomputable def laurentAt (a : ℂ) : RatFunc ℂ →+* LaurentSeries ℂ :=
  IsFractionRing.lift (polyToLaurentAt_injective a)

/-- Laurent expansion embedding `RatFunc ℂ →+* LaurentSeries ℂ` at `∞`. -/
noncomputable def laurentAtInf : RatFunc ℂ →+* LaurentSeries ℂ :=
  IsFractionRing.lift polyToLaurentInf_injective

@[simp] lemma laurentAt_algebraMap (a : ℂ) (p : ℂ[X]) :
    laurentAt a (algebraMap ℂ[X] (RatFunc ℂ) p) = polyToLaurentAt a p :=
  IsFractionRing.lift_algebraMap (polyToLaurentAt_injective a) p

@[simp] lemma laurentAtInf_algebraMap (p : ℂ[X]) :
    laurentAtInf (algebraMap ℂ[X] (RatFunc ℂ) p) = polyToLaurentInf p :=
  IsFractionRing.lift_algebraMap polyToLaurentInf_injective p

lemma laurentAt_C (a c : ℂ) : laurentAt a (RatFunc.C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_C, laurentAt_algebraMap]
  simp [polyToLaurentAt]

lemma laurentAt_X (a : ℂ) : laurentAt a RatFunc.X = HahnSeries.C a + HahnSeries.single 1 1 := by
  rw [← RatFunc.algebraMap_X, laurentAt_algebraMap]
  simp [polyToLaurentAt]

lemma laurentAtInf_C (c : ℂ) : laurentAtInf (RatFunc.C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_C, laurentAtInf_algebraMap]
  simp [polyToLaurentInf]

lemma laurentAtInf_X : laurentAtInf RatFunc.X = HahnSeries.single (-1 : ℤ) 1 := by
  rw [← RatFunc.algebraMap_X, laurentAtInf_algebraMap]
  simp [polyToLaurentInf]

/-! ## 2. Residues on `ℙ¹_ℂ` and the Global Residue Theorem -/

/-- Residue of `f dx` at a finite point `a ∈ ℂ`: coefficient of `(x - a)⁻¹`. -/
noncomputable def resRatFunc (a : ℂ) (f : RatFunc ℂ) : ℂ :=
  (laurentAt a f).coeff (-1)

/-- Residue of `f dx` at `∞`: coefficient of `T⁻¹` in `f(T⁻¹) d(T⁻¹) = -f(T⁻¹) T⁻² dT`,
which equals `-(laurentAtInf f).coeff 1`. -/
noncomputable def resRatFuncInf (f : RatFunc ℂ) : ℂ :=
  -((laurentAtInf f).coeff 1)

lemma resRatFunc_add (a : ℂ) (f g : RatFunc ℂ) :
    resRatFunc a (f + g) = resRatFunc a f + resRatFunc a g := by
  simp [resRatFunc, map_add]

lemma resRatFunc_smul (a c : ℂ) (f : RatFunc ℂ) :
    resRatFunc a (RatFunc.C c * f) = c * resRatFunc a f := by
  simp only [resRatFunc, map_mul, laurentAt_C, HahnSeries.C_apply, coeff_single_mul, sub_zero]

lemma resRatFuncInf_add (f g : RatFunc ℂ) :
    resRatFuncInf (f + g) = resRatFuncInf f + resRatFuncInf g := by
  simp [resRatFuncInf, map_add]; ring

lemma resRatFuncInf_smul (c : ℂ) (f : RatFunc ℂ) :
    resRatFuncInf (RatFunc.C c * f) = c * resRatFuncInf f := by
  simp only [resRatFuncInf, map_mul, laurentAtInf_C, HahnSeries.C_apply, coeff_single_mul, sub_zero]
  ring

/-- Helper: a Laurent series whose support lies in `ℤ≥0` (non-negative order). -/
private def IsNonnegOrd (s : LaurentSeries ℂ) : Prop :=
  ∀ m : ℤ, m < 0 → s.coeff m = 0

private lemma isNonnegOrd_mul {s t : LaurentSeries ℂ}
    (hs : IsNonnegOrd s) (ht : IsNonnegOrd t) : IsNonnegOrd (s * t) := by
  intro m hm
  by_cases hs0 : s = 0
  · simp [hs0]
  by_cases ht0 : t = 0
  · simp [ht0]
  have hs_ord : 0 ≤ s.order := by
    by_contra hlt
    push Not at hlt
    exact coeff_order_ne_zero hs0 (hs s.order hlt)
  have ht_ord : 0 ≤ t.order := by
    by_contra hlt
    push Not at hlt
    exact coeff_order_ne_zero ht0 (ht t.order hlt)
  have hmul_ord : (s * t).order = s.order + t.order := HahnSeries.order_mul hs0 ht0
  exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

private lemma isNonnegOrd_pow {s : LaurentSeries ℂ} (hs : IsNonnegOrd s) (k : ℕ) :
    IsNonnegOrd (s ^ k) := by
  induction k with
  | zero =>
    intro m hm
    rw [pow_zero, HahnSeries.coeff_one]
    simp [show m ≠ 0 by omega]
  | succ k ih =>
    rw [pow_succ]
    exact isNonnegOrd_mul ih hs

private lemma isNonnegOrd_inv {s : LaurentSeries ℂ} (hs : IsNonnegOrd s) (h0 : s.coeff 0 ≠ 0) :
    IsNonnegOrd s⁻¹ := by
  have hs_ne : s ≠ 0 := fun h => h0 (by rw [h, HahnSeries.coeff_zero])
  have hord : s.order = 0 := by
    apply le_antisymm
    · exact HahnSeries.order_le_of_coeff_ne_zero h0
    · by_contra hlt
      push Not at hlt
      exact coeff_order_ne_zero hs_ne (hs s.order hlt)
  have hinv_ord : s⁻¹.order = 0 := by
    have h1 : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_ne
    have hne : s⁻¹ ≠ 0 := inv_ne_zero hs_ne
    have hadd := HahnSeries.order_mul hs_ne hne
    rw [h1, HahnSeries.order_one, hord, zero_add] at hadd
    exact hadd.symm
  intro m hm
  exact HahnSeries.coeff_eq_zero_of_lt_order (by omega : m < s⁻¹.order)

private lemma polyToLaurentAt_isNonnegOrd (a : ℂ) (p : ℂ[X]) :
    IsNonnegOrd (polyToLaurentAt a p) := by
  intro m hm
  rw [polyToLaurentAt_coeff]
  simp [show ¬ (0 ≤ m) by omega]

lemma resRatFunc_poly (a : ℂ) (p : ℂ[X]) :
    resRatFunc a (algebraMap ℂ[X] (RatFunc ℂ) p) = 0 := by
  rw [resRatFunc, laurentAt_algebraMap]
  exact polyToLaurentAt_isNonnegOrd a p (-1) (by omega)

lemma resRatFuncInf_poly (p : ℂ[X]) :
    resRatFuncInf (algebraMap ℂ[X] (RatFunc ℂ) p) = 0 := by
  rw [resRatFuncInf, laurentAtInf_algebraMap, polyToLaurentInf_coeff]
  simp

lemma resRatFunc_eq_zero_of_eval_ne_zero (a : ℂ) (p q : ℂ[X]) (hq : q.eval a ≠ 0) :
    resRatFunc a (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) = 0 := by
  rw [resRatFunc, map_div₀, laurentAt_algebraMap, laurentAt_algebraMap, div_eq_mul_inv]
  have hq0 : (polyToLaurentAt a q).coeff 0 ≠ 0 := by
    rw [polyToLaurentAt_coeff]
    simpa [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp] using hq
  exact isNonnegOrd_mul (polyToLaurentAt_isNonnegOrd a p)
    (isNonnegOrd_inv (polyToLaurentAt_isNonnegOrd a q) hq0) (-1) (by omega)

private lemma laurentAt_sub_C_same (a : ℂ) :
    laurentAt a (RatFunc.X - RatFunc.C a) = HahnSeries.single (1 : ℤ) 1 := by
  rw [map_sub, laurentAt_X, laurentAt_C, add_sub_cancel_left]

private lemma inv_single_one_pow (k : ℕ) :
    ((HahnSeries.single (1 : ℤ) (1 : ℂ))⁻¹) ^ k = HahnSeries.single (-(k : ℤ)) 1 := by
  have hinv : (HahnSeries.single (1 : ℤ) (1 : ℂ))⁻¹ = HahnSeries.single (-1 : ℤ) 1 := by
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single]
    simp [HahnSeries.single_zero_one]
  rw [hinv, single_pow_neg_one]

lemma resRatFunc_pole_same (a : ℂ) (k : ℕ) :
    resRatFunc a ((RatFunc.X - RatFunc.C a)⁻¹ ^ k) = if k = 1 then 1 else 0 := by
  rw [resRatFunc, map_pow, map_inv₀, laurentAt_sub_C_same, inv_single_one_pow,
    HahnSeries.coeff_single]
  by_cases hk : k = 1
  · subst hk; simp
  · simp [hk]; omega

lemma resRatFunc_pole_ne {a b : ℂ} (hab : b ≠ a) (k : ℕ) :
    resRatFunc b ((RatFunc.X - RatFunc.C a)⁻¹ ^ k) = 0 := by
  have hsub : RatFunc.X - RatFunc.C a =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C a) := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  have hpow : (RatFunc.X - RatFunc.C a)⁻¹ ^ k =
      algebraMap ℂ[X] (RatFunc ℂ) 1 /
        algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C a) ^ k) := by
    rw [hsub, map_one, map_pow, one_div, inv_pow]
  rw [hpow]
  refine resRatFunc_eq_zero_of_eval_ne_zero b 1 ((Polynomial.X - Polynomial.C a) ^ k) ?_
  simp [sub_ne_zero.mpr hab]

lemma resRatFuncInf_pole (a : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    resRatFuncInf ((RatFunc.X - RatFunc.C a)⁻¹ ^ k) = if k = 1 then -1 else 0 := by
  rw [resRatFuncInf, map_pow, map_inv₀, map_sub, laurentAtInf_X, laurentAtInf_C]
  set u : LaurentSeries ℂ := 1 - HahnSeries.single (1 : ℤ) a
  have hfact : HahnSeries.single (-1 : ℤ) (1 : ℂ) - HahnSeries.C a =
      HahnSeries.single (-1 : ℤ) 1 * u := by
    dsimp [u]
    rw [mul_sub, mul_one, HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.C_apply]
  have hu_nn : IsNonnegOrd u := by
    intro m hm
    change (1 : LaurentSeries ℂ).coeff m - (HahnSeries.single (1 : ℤ) a).coeff m = 0
    rw [HahnSeries.coeff_one, HahnSeries.coeff_single]
    simp [show m ≠ 0 by omega, show m ≠ 1 by omega]
  have hu0 : u.coeff 0 = 1 := by
    change (1 : LaurentSeries ℂ).coeff 0 - (HahnSeries.single (1 : ℤ) a).coeff 0 = 1
    rw [HahnSeries.coeff_one, HahnSeries.coeff_single]
    simp
  have huinv_nn : IsNonnegOrd u⁻¹ := isNonnegOrd_inv hu_nn (by rw [hu0]; exact one_ne_zero)
  have huinv0 : u⁻¹.coeff 0 = 1 := by
    have hu_ne : u ≠ 0 := fun h => by rw [h, HahnSeries.coeff_zero] at hu0; exact zero_ne_one hu0
    have huinv_ne : u⁻¹ ≠ 0 := inv_ne_zero hu_ne
    have hu_ord : u.order = 0 := by
      apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hu0]; exact one_ne_zero))
      by_contra hlt; push Not at hlt
      exact coeff_order_ne_zero hu_ne (hu_nn u.order hlt)
    have huinv_ord : u⁻¹.order = 0 := by
      have hadd := HahnSeries.order_mul hu_ne huinv_ne
      rw [mul_inv_cancel₀ hu_ne, HahnSeries.order_one, hu_ord, zero_add] at hadd
      exact hadd.symm
    have hlead := HahnSeries.leadingCoeff_mul (x := u) (y := u⁻¹)
    rw [mul_inv_cancel₀ hu_ne, HahnSeries.leadingCoeff_one] at hlead
    rw [HahnSeries.leadingCoeff_of_ne_zero hu_ne, HahnSeries.leadingCoeff_of_ne_zero huinv_ne,
      untop_orderTop_eq_order hu_ne, untop_orderTop_eq_order huinv_ne,
      hu_ord, huinv_ord, hu0, one_mul] at hlead
    exact hlead.symm
  have hsinv : (HahnSeries.single (-1 : ℤ) (1 : ℂ))⁻¹ = HahnSeries.single (1 : ℤ) 1 := by
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single]
    simp [HahnSeries.single_zero_one]
  rw [hfact, mul_inv, hsinv, mul_pow, single_pow_one]
  have hpow_eq : (u⁻¹ ^ k * HahnSeries.single (k : ℤ) 1).coeff 1 =
      (u⁻¹ ^ k).coeff (1 - (k : ℤ)) := by
    rw [mul_comm, coeff_single_mul, one_mul]
  rw [mul_comm (HahnSeries.single (k : ℤ) 1), hpow_eq]
  by_cases hk1 : k = 1
  · subst hk1
    simp [huinv0]
  · simp only [hk1, ↓reduceIte]
    have hlt : (1 : ℤ) - (k : ℤ) < 0 := by omega
    rw [isNonnegOrd_pow huinv_nn k _ hlt, neg_zero]

/-- Partial-fraction decomposition over `ℂ`: every `p / q` (`q ≠ 0`) has total residue `0`. -/
private lemma ratFunc_residue_sum_div (p q : ℂ[X]) (hq : q ≠ 0) (S : Finset ℂ)
    (hS : ∀ a : ℂ, q.eval a = 0 → a ∈ S) :
    (∑ a ∈ S, resRatFunc a (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q)) +
      resRatFuncInf (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) = 0 := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    by_cases hdeg0 : n = 0
    · subst hdeg0
      set c0 : ℂ := q.coeff 0
      have hqC : q = Polynomial.C c0 := Polynomial.eq_C_of_natDegree_eq_zero hn
      have hc0 : c0 ≠ 0 := fun hc => hq (by rw [hqC, hc, map_zero])
      have hdiv : algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q =
          algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c0⁻¹ * p) := by
        rw [hqC, map_mul, div_eq_iff (by
          intro h0
          have := (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (h0.trans (map_zero _).symm)
          exact hc0 (by simpa using congrArg (fun r : ℂ[X] => r.coeff 0) this))]
        rw [mul_assoc, ← map_mul, ← map_mul]
        congr 1
        rw [mul_comm p, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      rw [hdiv, resRatFuncInf_poly, add_zero]
      exact Finset.sum_eq_zero fun a _ => resRatFunc_poly a _
    · have hpos : 0 < q.natDegree := by omega
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q (Polynomial.natDegree_pos_iff_degree_pos.mp hpos).ne'
      have hrS : r ∈ S := hS r hr
      set m : ℕ := q.rootMultiplicity r
      have hm_pos : 1 ≤ m := Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hq).mpr hr)
      have hdvd : (Polynomial.X - Polynomial.C r) ^ m ∣ q := Polynomial.pow_rootMultiplicity_dvd q r
      obtain ⟨q₁, hq_eq⟩ := hdvd
      have hq₁_ne : q₁ ≠ 0 := fun h0 => hq (by rw [hq_eq, h0, mul_zero])
      have hq₁_ev : q₁.eval r ≠ 0 := by
        intro h0
        have hpos1 : 0 < q₁.rootMultiplicity r := (Polynomial.rootMultiplicity_pos hq₁_ne).mpr h0
        have hmul := Polynomial.rootMultiplicity_mul (hq_eq ▸ hq) (x := r)
        rw [← hq_eq, Polynomial.rootMultiplicity_X_sub_C_pow] at hmul
        omega
      have hcop : IsCoprime ((Polynomial.X - Polynomial.C r) ^ m) q₁ := by
        refine IsCoprime.pow_left ?_
        have hirr : Irreducible (Polynomial.X - Polynomial.C r) := Polynomial.irreducible_X_sub_C r
        exact hirr.coprime_iff_not_dvd.mpr fun h => hq₁_ev (Polynomial.dvd_iff_isRoot.mp h)
      obtain ⟨u, v, huv⟩ := hcop
      have hsplit : algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q =
          algebraMap ℂ[X] (RatFunc ℂ) (p * v) /
            algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C r) ^ m) +
          algebraMap ℂ[X] (RatFunc ℂ) (p * u) / algebraMap ℂ[X] (RatFunc ℂ) q₁ := by
        have hlin_ne : algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C r) ^ m) ≠ 0 := by
          intro h0
          have h1 := (IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (h0.trans (map_zero _).symm)
          exact pow_ne_zero m (Polynomial.X_sub_C_ne_zero r) h1
        have hq1_ne' : algebraMap ℂ[X] (RatFunc ℂ) q₁ ≠ 0 := by
          intro h0
          exact hq₁_ne ((IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (h0.trans (map_zero _).symm))
        rw [hq_eq, map_mul]
        field_simp [hlin_ne, hq1_ne']
        have huv' := congrArg (algebraMap ℂ[X] (RatFunc ℂ)) huv
        simp only [map_add, map_mul, map_one] at huv' ⊢
        linear_combination (algebraMap ℂ[X] (RatFunc ℂ) p) * huv'.symm
      rw [hsplit]
      simp_rw [resRatFunc_add, resRatFuncInf_add, Finset.sum_add_distrib]
      have hdeg_q₁ : q₁.natDegree < n := by
        have h1 : q.natDegree = ((Polynomial.X - Polynomial.C r) ^ m).natDegree + q₁.natDegree := by
          rw [hq_eq, Polynomial.natDegree_mul (pow_ne_zero m (Polynomial.X_sub_C_ne_zero r)) hq₁_ne]
        have h2 : ((Polynomial.X - Polynomial.C r) ^ m).natDegree = m := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        omega
      have hS₁ : ∀ a : ℂ, q₁.eval a = 0 → a ∈ S := fun a ha =>
        hS a (by rw [hq_eq, Polynomial.eval_mul, ha, mul_zero])
      have hsecond :
          (∑ a ∈ S, resRatFunc a (algebraMap ℂ[X] (RatFunc ℂ) (p * u) /
              algebraMap ℂ[X] (RatFunc ℂ) q₁)) +
            resRatFuncInf (algebraMap ℂ[X] (RatFunc ℂ) (p * u) /
              algebraMap ℂ[X] (RatFunc ℂ) q₁) = 0 :=
        ih q₁.natDegree hdeg_q₁ (p * u) q₁ hq₁_ne hS₁ rfl
      have hfirst : ∀ (k : ℕ) (w : ℂ[X]),
          (∑ a ∈ S, resRatFunc a (algebraMap ℂ[X] (RatFunc ℂ) w /
              algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C r) ^ k))) +
            resRatFuncInf (algebraMap ℂ[X] (RatFunc ℂ) w /
              algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C r) ^ k)) = 0 := by
        intro k
        induction k with
        | zero =>
          intro w
          simp only [pow_zero, map_one, div_one, resRatFuncInf_poly, add_zero]
          exact Finset.sum_eq_zero fun a _ => resRatFunc_poly a w
        | succ k ihk =>
          intro w
          let c : ℂ := w.eval r
          have hdvd_lin : Polynomial.X - Polynomial.C r ∣ w - Polynomial.C c :=
            Polynomial.dvd_iff_isRoot.mpr (by simp [c])
          obtain ⟨w', hw'⟩ := hdvd_lin
          have hw_eq : w = Polynomial.C c + (Polynomial.X - Polynomial.C r) * w' := by
            linear_combination hw'
          have hlin_ne : algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C r) ≠ 0 := by
            intro h0
            exact Polynomial.X_sub_C_ne_zero r
              ((IsFractionRing.injective ℂ[X] (RatFunc ℂ)) (h0.trans (map_zero _).symm))
          have hdiv_step :
              algebraMap ℂ[X] (RatFunc ℂ) w /
                algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C r) ^ (k + 1)) =
              RatFunc.C c * (RatFunc.X - RatFunc.C r)⁻¹ ^ (k + 1) +
              algebraMap ℂ[X] (RatFunc ℂ) w' /
                algebraMap ℂ[X] (RatFunc ℂ) ((Polynomial.X - Polynomial.C r) ^ k) := by
            rw [hw_eq, map_add, map_mul, pow_succ', map_mul]
            have hXsub : RatFunc.X - RatFunc.C r =
                algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X - Polynomial.C r) := by
              rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
            have hCeq : RatFunc.C c = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C c) :=
              (RatFunc.algebraMap_C c).symm
            rw [hXsub, hCeq, map_pow, inv_pow, ← div_eq_mul_inv]
            rw [add_div, mul_div_mul_left _ _ hlin_ne]
            rw [pow_succ']
          rw [hdiv_step]
          simp_rw [resRatFunc_add, resRatFuncInf_add, Finset.sum_add_distrib]
          have hterm :
              (∑ a ∈ S, resRatFunc a (RatFunc.C c * (RatFunc.X - RatFunc.C r)⁻¹ ^ (k + 1))) +
                resRatFuncInf (RatFunc.C c * (RatFunc.X - RatFunc.C r)⁻¹ ^ (k + 1)) = 0 := by
            rw [Finset.sum_eq_single r]
            · rw [resRatFunc_smul, resRatFuncInf_smul, resRatFunc_pole_same,
                resRatFuncInf_pole r (by omega)]
              split_ifs <;> ring
            · intro b _ hbr
              rw [resRatFunc_smul, resRatFunc_pole_ne hbr, mul_zero]
            · intro h; exact absurd hrS h
          linear_combination hterm + ihk w'
      linear_combination hfirst m (p * v) + hsecond

/-- **Global Residue Theorem on `ℙ¹_ℂ`**: for every rational function `f : RatFunc ℂ` and every
finite set `S : Finset ℂ` containing all roots of `f.denom`, the sum of all residues of `f dx`
at points in `S` plus the residue at `∞` equals `0`. -/
theorem ratFunc_residue_sum_eq_zero (f : RatFunc ℂ) (S : Finset ℂ)
    (hS : ∀ a : ℂ, f.denom.eval a = 0 → a ∈ S) :
    (∑ a ∈ S, resRatFunc a f) + resRatFuncInf f = 0 := by
  have hnum_denom : f = algebraMap ℂ[X] (RatFunc ℂ) f.num / algebraMap ℂ[X] (RatFunc ℂ) f.denom :=
    (RatFunc.num_div_denom f).symm
  rw [hnum_denom]
  exact ratFunc_residue_sum_div f.num f.denom (RatFunc.denom_ne_zero f) S hS

/-! ## 3. Formal Laurent Ramified Trace-Residue Formulas -/

/-- Ramified embedding `t ↦ u^e` (`e ≥ 1`) inside `LaurentSeries ℂ`. -/
noncomputable def laurentPowEmbed (e : ℕ) (he : 0 < e) : LaurentSeries ℂ →+* LaurentSeries ℂ :=
  HahnSeries.embDomainRingHom
    { toFun := fun m : ℤ => (e : ℤ) * m
      map_zero' := mul_zero _
      map_add' := fun a b => mul_add _ a b }
    (fun a b h => mul_left_cancel₀ (by omega : (e : ℤ) ≠ 0) h)
    (fun a b => mul_le_mul_iff_right₀ (by omega : (0 : ℤ) < (e : ℤ)))

lemma laurentPowEmbed_coeff_mul (e : ℕ) (he : 0 < e) (g : LaurentSeries ℂ) (m : ℤ) :
    (laurentPowEmbed e he g).coeff ((e : ℤ) * m) = g.coeff m :=
  HahnSeries.embDomain_coeff

lemma laurentPowEmbed_single (e : ℕ) (he : 0 < e) (m : ℤ) (c : ℂ) :
    laurentPowEmbed e he (HahnSeries.single m c) = HahnSeries.single ((e : ℤ) * m) c :=
  HahnSeries.embDomain_single

/-- Trace `Tr_{ℂ((u)) / ℂ((u^e))}(f)` as an explicit `LaurentSeries ℂ`:
its `m`-th coefficient is `e * f.coeff (m * e)`. -/
noncomputable def laurentPowTrace (e : ℕ) (he : 0 < e) (f : LaurentSeries ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofSuppBddBelow (fun m => (e : ℂ) * f.coeff (m * (e : ℤ))) <| by
    refine ⟨min 0 f.order - 1, fun m hm => ?_⟩
    simp only [Function.mem_support, ne_eq] at hm
    have hcoeff : f.coeff (m * (e : ℤ)) ≠ 0 := right_ne_zero_of_mul hm
    have hge : f.order ≤ m * (e : ℤ) := HahnSeries.order_le_of_coeff_ne_zero hcoeff
    have he1 : (1 : ℤ) ≤ (e : ℤ) := by omega
    by_cases hm0 : 0 ≤ m
    · have : min 0 f.order ≤ 0 := min_le_left 0 f.order
      omega
    · have hle : m * (e : ℤ) ≤ m := by nlinarith
      have : min 0 f.order ≤ f.order := min_le_right 0 f.order
      omega

@[simp] lemma laurentPowTrace_coeff (e : ℕ) (he : 0 < e) (f : LaurentSeries ℂ) (m : ℤ) :
    (laurentPowTrace e he f).coeff m = (e : ℂ) * f.coeff (m * (e : ℤ)) := rfl

/-- **Finite Trace-Residue Identity**: for `t = u^e` (`e ≥ 1`),
`Res_t(Tr(f) dt) = Res_u(f * d(u^e))`. -/
theorem laurentPowTrace_res_finite (e : ℕ) (he : 0 < e) (f : LaurentSeries ℂ) :
    (laurentPowTrace e he f).coeff (-1) =
      (f * HahnSeries.single ((e : ℤ) - 1) (e : ℂ)).coeff (-1) := by
  rw [laurentPowTrace_coeff, mul_comm f, coeff_single_mul]
  congr 1
  congr 1
  omega

/-- **Infinite Trace-Residue Identity**: for `x = t⁻¹ = u^{-e}` (`e ≥ 1`),
`-Res_∞(Tr(f) dt) = Res_u(f * d(u^{-e}))`. -/
theorem laurentPowTrace_res_inf (e : ℕ) (he : 0 < e) (f : LaurentSeries ℂ) :
    -((laurentPowTrace e he f).coeff 1) =
      (f * HahnSeries.single (-(e : ℤ) - 1) (-(e : ℂ))).coeff (-1) := by
  rw [laurentPowTrace_coeff, mul_comm f, coeff_single_mul]
  have h1 : (-(1 : ℤ)) - (-(e : ℤ) - 1) = (e : ℤ) := by omega
  have h2 : (1 : ℤ) * (e : ℤ) = (e : ℤ) := one_mul _
  rw [h1, h2]
  ring

/-! ## 4. Logarithmic Derivative Residue Formula in `LaurentSeries ℂ` -/

/-- For every nonzero `f : LaurentSeries ℂ`, the residue of the logarithmic derivative `f' / f`
equals `f.order`. -/
theorem laurent_logDeriv_res {f : LaurentSeries ℂ} (hf : f ≠ 0) :
    (LaurentSeries.derivative ℂ f / f).coeff (-1) = (f.order : ℂ) := by
  set n : ℤ := f.order
  set u : LaurentSeries ℂ := HahnSeries.single (-n) 1 * f
  have hf_eq : f = HahnSeries.single n 1 * u := by
    dsimp [u]
    rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, one_mul,
      HahnSeries.single_zero_one, one_mul]
  have hu_nn : IsNonnegOrd u := by
    intro m hm
    dsimp [u]
    rw [coeff_single_mul, one_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega : m - -n < f.order)
  have hu0 : u.coeff 0 ≠ 0 := by
    dsimp [u]
    rw [coeff_single_mul, one_mul]
    simpa [n] using coeff_order_ne_zero hf
  have hu_ne : u ≠ 0 := fun h => hu0 (by rw [h, HahnSeries.coeff_zero])
  have hs_ne : HahnSeries.single n (1 : ℂ) ≠ 0 := by
    intro h0
    have := congrArg (fun s : LaurentSeries ℂ => s.coeff n) h0
    simp at this
  have hdu_nn : IsNonnegOrd (LaurentSeries.derivative ℂ u) := by
    intro m hm
    change Ring.choose (m + 1) 1 • u.coeff (m + 1) = 0
    by_cases hm1 : m = -1
    · subst hm1; simp
    · rw [hu_nn (m + 1) (by omega), smul_zero]
  have hderiv : LaurentSeries.derivative ℂ f =
      HahnSeries.single (n - 1) (n : ℂ) * u + HahnSeries.single n 1 * LaurentSeries.derivative ℂ u := by
    ext m
    have hL : (LaurentSeries.derivative ℂ f).coeff m =
        ((m + 1 : ℤ) : ℂ) * u.coeff (m + 1 - n) := by
      rw [hf_eq, LaurentSeries.derivative, LaurentSeries.hasseDeriv_coeff, coeff_single_mul, one_mul]
      have hcho : Ring.choose (m + 1) 1 = m + 1 := by simp [Ring.choose]
      rw [Nat.cast_one, hcho, zsmul_eq_mul]
    have hR1 : (HahnSeries.single (n - 1) (n : ℂ) * u).coeff m =
        (n : ℂ) * u.coeff (m + 1 - n) := by
      rw [coeff_single_mul, show m - (n - 1) = m + 1 - n by omega]
    have hR2 : (HahnSeries.single n 1 * LaurentSeries.derivative ℂ u).coeff m =
        ((m + 1 - n : ℤ) : ℂ) * u.coeff (m + 1 - n) := by
      rw [coeff_single_mul, one_mul, LaurentSeries.derivative, LaurentSeries.hasseDeriv_coeff]
      have hcho : Ring.choose (m - n + 1) 1 = m - n + 1 := by simp [Ring.choose]
      rw [Nat.cast_one, hcho, zsmul_eq_mul, show m - n + 1 = m + 1 - n by omega]
    rw [HahnSeries.coeff_add, hL, hR1, hR2]
    push_cast
    ring
  have hdiv : LaurentSeries.derivative ℂ f / f =
      HahnSeries.single (-1 : ℤ) (n : ℂ) + LaurentSeries.derivative ℂ u / u := by
    have hprod : HahnSeries.single (-1 : ℤ) (n : ℂ) * HahnSeries.single n 1 =
        HahnSeries.single (n - 1) (n : ℂ) := by
      rw [HahnSeries.single_mul_single, mul_one, show (-1 : ℤ) + n = n - 1 by omega]
    have hhelper : ∀ (a b c d e : LaurentSeries ℂ), a ≠ 0 → b ≠ 0 → c * a = d →
        (d * b + a * e) / (a * b) = c + e / b := by
      intro a b c d e ha hb hca
      rw [add_div, ← hca, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero ha hb),
        mul_div_mul_left _ _ ha]
    rw [hderiv, hf_eq]
    exact hhelper (HahnSeries.single n 1) u (HahnSeries.single (-1 : ℤ) (n : ℂ))
      (HahnSeries.single (n - 1) (n : ℂ)) (LaurentSeries.derivative ℂ u) hs_ne hu_ne hprod
  rw [hdiv, HahnSeries.coeff_add, HahnSeries.coeff_single_same, div_eq_mul_inv,
    isNonnegOrd_mul hdu_nn (isNonnegOrd_inv hu_nn hu0) (-1) (by omega), add_zero]

end BdmtvSplitCartan13.Stage3

end MergedPart1

section MergedPart2

/-!
# Stage 3 (Complex Analytic Charts, Holomorphic Primitives, and Local Abel–Jacobi IFT on `Q_f(ℂ)`)

Provides the self-contained complex analytic foundation for `Stage3/ComplexAbelJacobi.lean`:
1. Smoothness of `Q_f` over `ℂ` (from `Stage2.qf_smooth_away_13`) and compactness of the
   unit-sphere model `qfSphere ⊂ ℂ³`.
2. Holomorphic Implicit Function Theorem (`holo_implicit_branch`) via Mathlib's
   `HasStrictFDerivAt.toOpenPartialHomeomorph` over `ℂ`.
3. Holomorphic primitive on a disk (`holoInt f z = z * ∫_0^1 f(s*z) ds`) with exact
   `HasDerivAt (holoInt f) (f z) z` and `HasStrictDerivAt (holoInt f) (f z) z` (no Cauchy
   integral theorem needed!).
4. Explicit smooth local charts `γ₀, γ₁, γ₂` around the non-collinear basepoints
   `P₀ = (1, 0, 0)`, `P₁ = (0, 1, 0)`, `P₄ = (1, 1, 1)`, the local Abel–Jacobi map
   `ajLoc : ℂ³ → ℂ³` with self-inverse Jacobian `J₀ = !![1, 0, -1; 0, 1, -1; 0, 0, -1]`,
   and its local holomorphic inverse `ajInv` on a ball `B(0, ε₀)`.
-/

open MeasureTheory Set Filter Topology
open scoped Classical Interval

namespace BdmtvSplitCartan13.Stage3

/-! ## 1. Smoothness over `ℂ` and Compactness of `qfSphere` -/

theorem qf_smooth_complex {x y z : ℂ} (hnz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hQ : qfPoly x y z = 0) :
    qfDx x y z ≠ 0 ∨ qfDy x y z ≠ 0 ∨ qfDz x y z ≠ 0 :=
  Stage2.qf_smooth_away_13_grad_ne_zero (by norm_num) hnz hQ

/-- Unit-sphere representatives of `Q_f(ℂ)` inside `Fin 3 → ℂ`. -/
def qfSphere : Set (Fin 3 → ℂ) :=
  { p | ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2 = 1 ∧ qfPoly (p 0) (p 1) (p 2) = 0 }

theorem qfSphere_isCompact : IsCompact qfSphere := by
  have hclosed : IsClosed qfSphere := by
    have hc1 : Continuous (fun p : Fin 3 → ℂ => ‖p 0‖ ^ 2 + ‖p 1‖ ^ 2 + ‖p 2‖ ^ 2) := by
      fun_prop
    have hc2 : Continuous (fun p : Fin 3 → ℂ => qfPoly (p 0) (p 1) (p 2)) := by
      unfold qfPoly; fun_prop
    exact (isClosed_eq hc1 (continuous_const (y := (1 : ℝ)))).inter
      (isClosed_eq hc2 (continuous_const (y := (0 : ℂ))))
  have hsub : qfSphere ⊆ Metric.closedBall (0 : Fin 3 → ℂ) 1 := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hsq : ‖p i‖ ^ 2 ≤ 1 := by
      have h1 := hp.1
      fin_cases i <;> dsimp <;> nlinarith [sq_nonneg ‖p 0‖, sq_nonneg ‖p 1‖, sq_nonneg ‖p 2‖]
    nlinarith [norm_nonneg (p i)]
  exact (isCompact_closedBall (0 : Fin 3 → ℂ) 1).of_isClosed_subset hclosed hsub

/-! ## 2. Holomorphic Implicit Function Theorem on `ℂ × ℂ` -/

/-- Explicit `2 × 2` lower-triangular `ℂ`-linear automorphism `(dt, dw) ↦ (dt, a*dt + c*dw)`
for `c ≠ 0`. -/
noncomputable def lowerTriEquiv (a c : ℂ) (hc : c ≠ 0) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1, a * p.1 + c * p.2)
      invFun := fun q => (q.1, (q.2 - a * q.1) / c)
      map_add' := fun p q => by ext; simp; simp; ring
      map_smul' := fun r p => by ext; simp; simp; ring
      left_inv := fun p => by
        ext
        · rfl
        · dsimp; field_simp [hc]; ring
      right_inv := fun q => by
        ext
        · rfl
        · dsimp; field_simp [hc]; ring }

/-- **Holomorphic Implicit Function Theorem**: for a `C^∞` complex map `G : ℂ × ℂ → ℂ` with
`G (t₀, w₀) = 0` and coord derivatives `Gt, Gw : ℂ × ℂ → ℂ` satisfying `Gw (t₀, w₀) ≠ 0`,
there exist `r > 0`, `δ > 0`, and a holomorphic local branch `w : ℂ → ℂ` with `w t₀ = w₀`,
`G (t, w t) = 0` on `B(t₀, r)`, local uniqueness on `B(t₀, r) × B(w₀, δ)`, and exact derivative
`w'(t) = -Gt (t, w t) / Gw (t, w t)`. -/
theorem holo_implicit_branch (G Gt Gw : ℂ × ℂ → ℂ) (t₀ w₀ : ℂ)
    (hG_smooth : ContDiff ℂ (⊤ : ℕ∞) G)
    (hG_deriv : ∀ p : ℂ × ℂ, HasFDerivAt G
      (Gt p • ContinuousLinearMap.fst ℂ ℂ ℂ + Gw p • ContinuousLinearMap.snd ℂ ℂ ℂ) p)
    (hG0 : G (t₀, w₀) = 0) (hGw0 : Gw (t₀, w₀) ≠ 0) :
    ∃ (r δ : ℝ) (w : ℂ → ℂ), 0 < r ∧ 0 < δ ∧
      w t₀ = w₀ ∧
      (∀ t ∈ Metric.ball t₀ r, G (t, w t) = 0 ∧ ‖w t - w₀‖ < δ ∧ Gw (t, w t) ≠ 0) ∧
      (∀ t ∈ Metric.ball t₀ r, ∀ w', ‖w' - w₀‖ < δ → G (t, w') = 0 → w' = w t) ∧
      ContDiffOn ℂ (⊤ : ℕ∞) w (Metric.ball t₀ r) ∧
      (∀ t ∈ Metric.ball t₀ r, HasDerivAt w (-(Gt (t, w t)) / Gw (t, w t)) t) := by
  let F : ℂ × ℂ → ℂ × ℂ := fun p => (p.1, G p)
  have hF_smooth : ContDiff ℂ (⊤ : ℕ∞) F := contDiff_fst.prodMk hG_smooth
  let L₀ : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) := lowerTriEquiv (Gt (t₀, w₀)) (Gw (t₀, w₀)) hGw0
  have hF_deriv0 : HasFDerivAt F (L₀ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (t₀, w₀) := by
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) (t₀, w₀) :=
      hasFDerivAt_fst
    have hprod := h1.prodMk (hG_deriv (t₀, w₀))
    convert hprod using 1
    ext <;> simp [L₀, lowerTriEquiv]
  have hF_strict : HasStrictFDerivAt F (L₀ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (t₀, w₀) :=
    hF_smooth.contDiffAt.hasStrictFDerivAt hF_deriv0 (by simp)
  let h := hF_strict.toOpenPartialHomeomorph F
  have hmem_src : (t₀, w₀) ∈ h.source := hF_strict.mem_toOpenPartialHomeomorph_source
  have hF0 : F (t₀, w₀) = (t₀, 0) := Prod.ext rfl hG0
  have hmem_tgt : (t₀, (0 : ℂ)) ∈ h.target := by
    rw [← hF0]
    exact h.map_source hmem_src
  -- Find an open product ball B(t₀, r₁) × B(w₀, δ) ⊆ h.source where Gw ≠ 0
  have hGw_cont : Continuous Gw := by
    have hf : Continuous (fun p => fderiv ℂ G p) := hG_smooth.continuous_fderiv (by simp)
    have heq : Gw = fun p => fderiv ℂ G p (0, 1) := by
      ext p
      rw [(hG_deriv p).fderiv]
      simp
    rw [heq]
    exact hf.clm_apply continuous_const
  have hU_open : IsOpen (h.source ∩ { p : ℂ × ℂ | Gw p ≠ 0 }) :=
    h.open_source.inter (isOpen_ne.preimage hGw_cont)
  have hU_mem : (t₀, w₀) ∈ h.source ∩ { p : ℂ × ℂ | Gw p ≠ 0 } := ⟨hmem_src, hGw0⟩
  obtain ⟨ε₁, hε₁_pos, hball₁⟩ := Metric.isOpen_iff.mp hU_open (t₀, w₀) hU_mem
  -- Define w(t) := (h.symm (t, 0)).2
  let w : ℂ → ℂ := fun t => (h.symm (t, 0)).2
  have hw_t0 : w t₀ = w₀ := by
    dsimp [w]
    have hsym : h.symm (t₀, 0) = (t₀, w₀) := by
      rw [← hF0]
      exact h.left_inv hmem_src
    rw [hsym]
  -- Continuity of t ↦ h.symm (t, 0) near t₀ gives r > 0 with (t, 0) ∈ h.target and h.symm (t, 0) ∈ B((t₀, w₀), ε₁)
  have hsymm_cont : ContinuousAt (fun t : ℂ => h.symm (t, (0 : ℂ))) t₀ := by
    have hc1 : ContinuousAt (fun t : ℂ => (t, (0 : ℂ))) t₀ :=
      continuousAt_id.prodMk continuousAt_const
    have hc2 : ContinuousAt h.symm (t₀, (0 : ℂ)) :=
      h.continuousOn_invFun.continuousAt (h.open_target.mem_nhds hmem_tgt)
    exact ContinuousAt.comp (g := h.symm) (f := fun t : ℂ => (t, (0 : ℂ))) hc2 hc1
  have htarget_nhds : { t : ℂ | (t, (0 : ℂ)) ∈ h.target } ∈ 𝓝 t₀ :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (h.open_target.mem_nhds hmem_tgt)
  have hball_nhds : { t : ℂ | h.symm (t, (0 : ℂ)) ∈ Metric.ball (t₀, w₀) ε₁ } ∈ 𝓝 t₀ := by
    refine hsymm_cont.preimage_mem_nhds ?_
    have hsym : h.symm (t₀, 0) = (t₀, w₀) := by
      rw [← hF0]; exact h.left_inv hmem_src
    rw [hsym]
    exact Metric.ball_mem_nhds (t₀, w₀) hε₁_pos
  have hall_nhds : ({ t : ℂ | (t, (0 : ℂ)) ∈ h.target } ∩
      { t : ℂ | h.symm (t, (0 : ℂ)) ∈ Metric.ball (t₀, w₀) ε₁ } ∩
      Metric.ball t₀ ε₁) ∈ 𝓝 t₀ :=
    Filter.inter_mem (Filter.inter_mem htarget_nhds hball_nhds) (Metric.ball_mem_nhds t₀ hε₁_pos)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hall_nhds
  refine ⟨r, ε₁, w, hr_pos, hε₁_pos, hw_t0, ?_, ?_, ?_, ?_⟩
  · -- G (t, w t) = 0 ∧ ‖w t - w₀‖ < ε₁ ∧ Gw (t, w t) ≠ 0
    intro t ht
    have hmem := hr_sub ht
    have ht_tgt : (t, (0 : ℂ)) ∈ h.target := hmem.1.1
    have hsym_ball : h.symm (t, (0 : ℂ)) ∈ Metric.ball (t₀, w₀) ε₁ := hmem.1.2
    have hF_sym : F (h.symm (t, (0 : ℂ))) = (t, 0) := h.right_inv ht_tgt
    have hfst : (h.symm (t, (0 : ℂ))).1 = t := congrArg Prod.fst hF_sym
    have hpair : h.symm (t, (0 : ℂ)) = (t, w t) := Prod.ext hfst rfl
    have hG_eq : G (t, w t) = 0 := by
      rw [← hpair]; exact congrArg Prod.snd hF_sym
    have hw_dist : ‖w t - w₀‖ < ε₁ := by
      rw [Metric.mem_ball, Prod.dist_eq, hpair] at hsym_ball
      have h2 := lt_of_le_of_lt (le_max_right _ _) hsym_ball
      simpa [dist_eq_norm] using h2
    have hGw_ne : Gw (t, w t) ≠ 0 := (hball₁ (hpair ▸ hsym_ball)).2
    exact ⟨hG_eq, hw_dist, hGw_ne⟩
  · -- Local uniqueness
    intro t ht w' hw' hGw'
    have hmem := hr_sub ht
    have hdist_t : dist t t₀ < ε₁ := Metric.mem_ball.mp hmem.2
    have hdist_w : dist w' w₀ < ε₁ := by simpa [dist_eq_norm] using hw'
    have hp_ball : (t, w') ∈ Metric.ball (t₀, w₀) ε₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hdist_t hdist_w
    have hp_src : (t, w') ∈ h.source := (hball₁ hp_ball).1
    have hFp : F (t, w') = (t, 0) := Prod.ext rfl hGw'
    have hinv := h.left_inv hp_src
    change h.symm (F (t, w')) = (t, w') at hinv
    rw [hFp] at hinv
    exact (congrArg Prod.snd hinv).symm
  · -- ContDiffOn ℂ ⊤ w (Metric.ball t₀ r)
    have hsym_smooth : ∀ t ∈ Metric.ball t₀ r, ContDiffAt ℂ (⊤ : ℕ∞) h.symm (t, (0 : ℂ)) := by
      intro t ht
      have hmem := hr_sub ht
      have ht_tgt : (t, (0 : ℂ)) ∈ h.target := hmem.1.1
      have hsym_ball : h.symm (t, (0 : ℂ)) ∈ Metric.ball (t₀, w₀) ε₁ := hmem.1.2
      have hsym_src : h.symm (t, (0 : ℂ)) ∈ h.source := (hball₁ hsym_ball).1
      have hGw_ne : Gw (h.symm (t, (0 : ℂ))) ≠ 0 := (hball₁ hsym_ball).2
      let L := lowerTriEquiv (Gt (h.symm (t, (0 : ℂ)))) (Gw (h.symm (t, (0 : ℂ)))) hGw_ne
      have hFd : HasFDerivAt F (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (h.symm (t, (0 : ℂ))) := by
        have hprod := hasFDerivAt_fst.prodMk (hG_deriv (h.symm (t, (0 : ℂ))))
        convert hprod using 1
        ext <;> simp [L, lowerTriEquiv]
      have hcd : ContDiffAt ℂ (⊤ : ℕ∞) F (h.symm (t, (0 : ℂ))) := hF_smooth.contDiffAt
      exact h.contDiffAt_symm ht_tgt hFd hcd
    intro t ht
    have hc1 : ContDiffAt ℂ (⊤ : ℕ∞) (fun z : ℂ => (z, (0 : ℂ))) t :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (contDiffAt_snd.comp _ ((hsym_smooth t ht).comp t hc1)).contDiffWithinAt
  · -- Exact derivative formula w'(t) = -Gt(t, w t) / Gw(t, w t)
    intro t ht
    have hmem := hr_sub ht
    have ht_tgt : (t, (0 : ℂ)) ∈ h.target := hmem.1.1
    have hsym_ball : h.symm (t, (0 : ℂ)) ∈ Metric.ball (t₀, w₀) ε₁ := hmem.1.2
    have hF_sym : F (h.symm (t, (0 : ℂ))) = (t, 0) := h.right_inv ht_tgt
    have hfst : (h.symm (t, (0 : ℂ))).1 = t := congrArg Prod.fst hF_sym
    have hpair : h.symm (t, (0 : ℂ)) = (t, w t) := Prod.ext hfst rfl
    have hGw_ne : Gw (t, w t) ≠ 0 := (hball₁ (hpair ▸ hsym_ball)).2
    let L := lowerTriEquiv (Gt (t, w t)) (Gw (t, w t)) hGw_ne
    have hFd : HasFDerivAt F (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (h.symm (t, (0 : ℂ))) := by
      rw [hpair]
      have hprod := hasFDerivAt_fst.prodMk (hG_deriv (t, w t))
      convert hprod using 1
      ext <;> simp [L, lowerTriEquiv]
    have hinv_d : HasFDerivAt h.symm (L.symm : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (t, (0 : ℂ)) :=
      h.hasFDerivAt_symm ht_tgt hFd
    have hline : HasFDerivAt (fun x : ℂ => (x, (0 : ℂ)))
        ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℂ) t)
    have hcomp1 := HasFDerivAt.comp (f := fun x : ℂ => (x, (0 : ℂ))) (g := h.symm) t hinv_d hline
    have hcomp := (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)).comp t hcomp1
    have hd := hcomp.hasDerivAt
    refine hd.congr_deriv ?_
    change (0 - Gt (t, w t) * 1) / Gw (t, w t) = -(Gt (t, w t)) / Gw (t, w t)
    ring

/-! ## 3. Holomorphic Primitive on a Complex Disk via Straight-Line Integral -/

/-- Straight-line complex integral `holoInt f z = z * ∫ s in (0 : ℝ)..1, f (s * z)`. -/
noncomputable def holoInt (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * ∫ s in (0 : ℝ)..1, f ((s : ℂ) * z)

lemma holoInt_zero (f : ℂ → ℂ) : holoInt f 0 = 0 := by
  simp [holoInt]

set_option maxHeartbeats 600000 in
/-- **Holomorphic Primitive Theorem (no Cauchy integral theorem needed!)**:
if `f` is `C¹` (`ℂ`-differentiable with continuous derivative) on `Metric.ball 0 r` (`r > 0`),
then `holoInt f` has `ℂ`-derivative `f z` (and strict `ℂ`-derivative `f z`) at EVERY
`z ∈ Metric.ball 0 r`. -/
theorem holoInt_hasDerivAt {f : ℂ → ℂ} {r : ℝ} (hf : ContDiffOn ℂ 1 f (Metric.ball 0 r))
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    HasDerivAt (holoInt f) (f z) z := by
  have hz_lt : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  let ρ : ℝ := (r - ‖z‖) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hsub_ball : ∀ w ∈ Metric.ball z ρ, ∀ s ∈ uIcc (0 : ℝ) 1, ((s : ℂ) * w) ∈ Metric.ball 0 r := by
    intro w hw s hs
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    have hw_norm : ‖w‖ < r := by
      have hd : ‖w - z‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - z) z
      dsimp [ρ] at hd
      linarith
    calc s * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg w)
      _ = ‖w‖ := one_mul _
      _ < r := hw_norm
  have hderiv_cont : ContinuousOn (deriv f) (Metric.ball 0 r) := by
    have hf' := hf.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    have heq : Set.EqOn (deriv f) (fun w => fderiv ℂ f w 1) (Metric.ball 0 r) := by
      intro w hw
      have hd := ((hf.differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
      change deriv f w = fderiv ℂ f w 1
      rw [hd.hasFDerivAt.fderiv]
      simp
    exact (hf'.clm_apply continuousOn_const).congr heq
  let F : ℂ → ℝ → ℂ := fun w s => f ((s : ℂ) * w)
  let F' : ℂ → ℝ → ℂ := fun w s => (s : ℂ) * deriv f ((s : ℂ) * w)
  have hF1 : ContinuousOn F.uncurry (Metric.ball z ρ ×ˢ uIcc (0 : ℝ) 1) := by
    have hmul_cont : Continuous (fun p : ℂ × ℝ => ((p.2 : ℂ) * p.1)) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
    exact hf.continuousOn.comp hmul_cont.continuousOn (fun p hp => hsub_ball p.1 hp.1 p.2 hp.2)
  have hF'_cont : ContinuousOn F'.uncurry (Metric.ball z ρ ×ˢ uIcc (0 : ℝ) 1) := by
    have hmul_cont : Continuous (fun p : ℂ × ℝ => ((p.2 : ℂ) * p.1)) :=
      (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
    have h1 : ContinuousOn (fun p : ℂ × ℝ => (p.2 : ℂ)) (Metric.ball z ρ ×ˢ uIcc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn
    have h2 : ContinuousOn (fun p : ℂ × ℝ => deriv f ((p.2 : ℂ) * p.1))
        (Metric.ball z ρ ×ˢ uIcc (0 : ℝ) 1) :=
      hderiv_cont.comp hmul_cont.continuousOn (fun p hp => hsub_ball p.1 hp.1 p.2 hp.2)
    exact h1.mul h2
  -- Uniform bound on F' over the compact neighborhood closedBall z (ρ / 2) × [0, 1]
  have hcb_sub : Metric.closedBall z (ρ / 2) ⊆ Metric.ball z ρ :=
    Metric.closedBall_subset_ball (by linarith)
  have hcomp_set : IsCompact (Metric.closedBall z (ρ / 2) ×ˢ uIcc (0 : ℝ) 1) :=
    (isCompact_closedBall z (ρ / 2)).prod isCompact_uIcc
  have hF'_cont_cb : ContinuousOn (fun p : ℂ × ℝ => ‖F'.uncurry p‖)
      (Metric.closedBall z (ρ / 2) ×ˢ uIcc (0 : ℝ) 1) :=
    (hF'_cont.mono (Set.prod_mono hcb_sub subset_rfl)).norm
  obtain ⟨M, hM⟩ := hcomp_set.exists_bound_of_continuousOn hF'_cont_cb
  have hg_deriv : HasDerivAt (fun w => ∫ s in (0 : ℝ)..1, f ((s : ℂ) * w))
      (∫ s in (0 : ℝ)..1, (s : ℂ) * deriv f ((s : ℂ) * z)) z := by
    have hFw_cont : ∀ w ∈ Metric.ball z ρ, ContinuousOn (F w) (uIcc (0 : ℝ) 1) := by
      intro w hw
      have hmul : ContinuousOn (fun s : ℝ => (s : ℂ) * w) (uIcc (0 : ℝ) 1) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      exact hf.continuousOn.comp hmul (fun s hs => hsub_ball w hw s hs)
    have hF'z_cont : ContinuousOn (F' z) (uIcc (0 : ℝ) 1) := by
      have hmul : ContinuousOn (fun s : ℝ => (s : ℂ) * z) (uIcc (0 : ℝ) 1) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have h2 : ContinuousOn (fun s : ℝ => deriv f ((s : ℂ) * z)) (uIcc (0 : ℝ) 1) :=
        hderiv_cont.comp hmul (fun s hs => hsub_ball z (Metric.mem_ball_self hρ_pos) s hs)
      exact Complex.continuous_ofReal.continuousOn.mul h2
    have h1 : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) (volume.restrict (Ι (0 : ℝ) 1)) := by
      filter_upwards [Metric.ball_mem_nhds z hρ_pos] with w hw
      exact ((hFw_cont w hw).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    have h2 : IntervalIntegrable (F z) volume (0 : ℝ) 1 :=
      (hFw_cont z (Metric.mem_ball_self hρ_pos)).intervalIntegrable
    have h3 : AEStronglyMeasurable (F' z) (volume.restrict (Ι (0 : ℝ) 1)) :=
      (hF'z_cont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    have h4 : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) 1 → ∀ w ∈ Metric.closedBall z (ρ / 2), ‖F' w s‖ ≤ M :=
      Filter.Eventually.of_forall fun s hs w hw => by
        have hle := hM (w, s) ⟨hw, Set.uIoc_subset_uIcc hs⟩
        simpa [Real.norm_eq_abs, abs_norm] using hle
    have h5 : IntervalIntegrable (fun _ : ℝ => M) volume (0 : ℝ) 1 := intervalIntegrable_const
    have h6 : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) 1 → ∀ w ∈ Metric.closedBall z (ρ / 2),
        HasDerivAt (fun x => F x s) (F' w s) w :=
      Filter.Eventually.of_forall fun s hs w hw => by
        have hsub : ((s : ℂ) * w) ∈ Metric.ball 0 r :=
          hsub_ball w (hcb_sub hw) s (Set.uIoc_subset_uIcc hs)
        have hfd : HasDerivAt f (deriv f ((s : ℂ) * w)) ((s : ℂ) * w) :=
          ((hf.differentiableOn one_ne_zero).differentiableAt
            (Metric.isOpen_ball.mem_nhds hsub)).hasDerivAt
        have hmul : HasDerivAt (fun y : ℂ => (s : ℂ) * y) (s : ℂ) w := by
          simpa using (hasDerivAt_id w).const_mul (s : ℂ)
        have hcomp := hfd.comp w hmul
        refine hcomp.congr_deriv ?_
        dsimp [F']; ring
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.closedBall_mem_nhds z (by linarith)) h1 h2 h3 h4 h5 h6).2
  have hprod := (hasDerivAt_id z).mul hg_deriv
  have hval : 1 * (∫ s in (0 : ℝ)..1, f ((s : ℂ) * z)) +
      z * (∫ s in (0 : ℝ)..1, (s : ℂ) * deriv f ((s : ℂ) * z)) = f z := by
    have hint1 : IntervalIntegrable (fun s : ℝ => f ((s : ℂ) * z)) volume 0 1 :=
      (hf.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        (fun s hs => hsub_ball z (Metric.mem_ball_self hρ_pos) s hs)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun s : ℝ => z * ((s : ℂ) * deriv f ((s : ℂ) * z))) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      have hc1 : ContinuousOn (fun s : ℝ => (s : ℂ) * z) (uIcc (0 : ℝ) 1) :=
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
      have hc2 : ContinuousOn (fun s : ℝ => deriv f ((s : ℂ) * z)) (uIcc (0 : ℝ) 1) :=
        hderiv_cont.comp hc1 (fun s hs => hsub_ball z (Metric.mem_ball_self hρ_pos) s hs)
      exact continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul hc2)
    rw [one_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint1 hint2]
    have hftc : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * f ((t : ℂ) * z))
          (f ((s : ℂ) * z) + z * ((s : ℂ) * deriv f ((s : ℂ) * z))) s := by
      intro s hs
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
      have hsz : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z s := by
        simpa using hof.mul_const z
      have hfd : HasDerivAt f (deriv f ((s : ℂ) * z)) ((s : ℂ) * z) :=
        ((hf.differentiableOn one_ne_zero).differentiableAt
          (Metric.isOpen_ball.mem_nhds (hsub_ball z (Metric.mem_ball_self hρ_pos) s hs))).hasDerivAt
      have hcomp : HasDerivAt (fun t : ℝ => f ((t : ℂ) * z))
          (deriv f ((s : ℂ) * z) * z) s :=
        ((hfd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hsz).congr_deriv (by simp [mul_comm])
      have hmul := hof.mul hcomp
      refine hmul.congr_deriv ?_
      ring
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc (hint1.add hint2)
    simpa using hres
  exact (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv hval

theorem holoInt_hasStrictDerivAt {f : ℂ → ℂ} {r : ℝ} (hf : ContDiffOn ℂ 1 f (Metric.ball 0 r))
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    HasStrictDerivAt (holoInt f) (f z) z := by
  have hdiff : ∀ w ∈ Metric.ball 0 r, HasDerivAt (holoInt f) (f w) w :=
    fun w hw => holoInt_hasDerivAt hf hw
  have hcont : ContDiffOn ℂ ((0 : ℕ) + 1) (holoInt f) (Metric.ball 0 r) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun w hw => (hdiff w hw).differentiableAt.differentiableWithinAt, ?_⟩
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact ⟨fun h => absurd h (by simp), hf.continuousOn.congr (fun w hw => (hdiff w hw).deriv)⟩
  exact (hcont.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).hasStrictDerivAt (hdiff z hz) (by simp)

/-! ## 4. Explicit Charts at `(P₀, P₁, P₄)` and Local Abel–Jacobi Inverse Function Theorem -/

/-- Partial derivative helpers for `qfPoly` on `ℂ × ℂ` in the 2 charts used at `P₀, P₁, P₄`. -/
private lemma hasFDerivAt_qf_x1 (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ => qfPoly 1 q.1 q.2)
      (qfDy 1 p.1 p.2 • ContinuousLinearMap.fst ℂ ℂ ℂ +
       qfDz 1 p.1 p.2 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  unfold qfPoly qfDy qfDz
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
  have hd := (((((((((hasFDerivAt_const (1 : ℂ) p |>.pow 3).mul h2).sub
    ((hasFDerivAt_const (1 : ℂ) p |>.pow 2).mul (h1.pow 2))).sub
    (((hasFDerivAt_const (3 : ℂ) p).mul (hasFDerivAt_const (1 : ℂ) p |>.pow 2)).mul (h2.pow 2))).add
    ((hasFDerivAt_const (1 : ℂ) p).mul (h1.pow 3))).add
    ((((hasFDerivAt_const (2 : ℂ) p).mul (hasFDerivAt_const (1 : ℂ) p)).mul h1).mul (h2.pow 2))).add
    ((hasFDerivAt_const (1 : ℂ) p).mul (h2.pow 3))).add
    ((h1.pow 2).mul (h2.pow 2))).sub
    (((hasFDerivAt_const (3 : ℂ) p).mul h1).mul (h2.pow 3))).add
    (h2.pow 4)
  convert hd using 1
  ext
  · simp; ring
  · simp; ring

private lemma hasFDerivAt_qf_y1 (p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ => qfPoly q.2 1 q.1)
      (qfDz p.2 1 p.1 • ContinuousLinearMap.fst ℂ ℂ ℂ +
       qfDx p.2 1 p.1 • ContinuousLinearMap.snd ℂ ℂ ℂ) p := by
  unfold qfPoly qfDz qfDx
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => q.1) (ContinuousLinearMap.fst ℂ ℂ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) p := hasFDerivAt_snd
  have hd := (((((((((h2.pow 3).mul h1).sub
    ((h2.pow 2).mul (hasFDerivAt_const (1 : ℂ) p |>.pow 2))).sub
    (((hasFDerivAt_const (3 : ℂ) p).mul (h2.pow 2)).mul (h1.pow 2))).add
    (h2.mul (hasFDerivAt_const (1 : ℂ) p |>.pow 3))).add
    ((((hasFDerivAt_const (2 : ℂ) p).mul h2).mul (hasFDerivAt_const (1 : ℂ) p)).mul (h1.pow 2))).add
    (h2.mul (h1.pow 3))).add
    ((hasFDerivAt_const (1 : ℂ) p |>.pow 2).mul (h1.pow 2))).sub
    (((hasFDerivAt_const (3 : ℂ) p).mul (hasFDerivAt_const (1 : ℂ) p)).mul (h1.pow 3))).add
    (h1.pow 4)
  convert hd using 1
  ext
  · simp; ring
  · simp; ring

/-- Existence of local holomorphic charts `γ₀, γ₁, γ₂` around `P₀, P₁, P₄` together with the
local Abel–Jacobi map `ajLoc` and its local inverse `ajInv` on a ball `B(0, ε₀)`. -/
structure LocalAJData where
  r₀ : ℝ
  hr₀ : 0 < r₀
  ε₀ : ℝ
  hε₀ : 0 < ε₀
  γ : Fin 3 → ℂ → (Fin 3 → ℂ)
  hγ_zero : γ 0 0 = ![1, 0, 0] ∧ γ 1 0 = ![0, 1, 0] ∧ γ 2 0 = ![1, 1, 1]
  hγ_on_Qf : ∀ (j : Fin 3) (t : ℂ), t ∈ Metric.ball 0 r₀ →
    qfPoly (γ j t 0) (γ j t 1) (γ j t 2) = 0
  hγ_smooth : ∀ (j : Fin 3) (i : Fin 3), ContDiffOn ℂ (⊤ : ℕ∞) (fun t => γ j t i) (Metric.ball 0 r₀)
  hγ_noncollinear : ∀ (t : Fin 3 → ℂ), (∀ j, t j ∈ Metric.ball 0 r₀) →
    (Matrix.of fun j i => γ j (t j) i).det ≠ 0
  hγ_inj : ∀ (j : Fin 3) (t₁ t₂ : ℂ), t₁ ∈ Metric.ball 0 r₀ → t₂ ∈ Metric.ball 0 r₀ →
    (∃ c : ℂ, c ≠ 0 ∧ γ j t₁ = c • γ j t₂) → t₁ = t₂
  hγ_disjoint : ∀ (j₁ j₂ : Fin 3), j₁ ≠ j₂ → ∀ (t₁ t₂ : ℂ),
    t₁ ∈ Metric.ball 0 r₀ → t₂ ∈ Metric.ball 0 r₀ →
    ¬ (∃ c : ℂ, c ≠ 0 ∧ γ j₁ t₁ = c • γ j₂ t₂)
  omegaPull : Fin 3 → Fin 3 → ℂ → ℂ
  homega_smooth : ∀ (j i : Fin 3), ContDiffOn ℂ 1 (omegaPull j i) (Metric.ball 0 r₀)
  ajLoc : (Fin 3 → ℂ) → (Fin 3 → ℂ)
  hajLoc_def : ∀ (t : Fin 3 → ℂ) (i : Fin 3),
    ajLoc t i = ∑ j : Fin 3, holoInt (omegaPull j i) (t j)
  ajInv : (Fin 3 → ℂ) → (Fin 3 → ℂ)
  hajInv_zero : ajInv 0 = 0
  hajInv_ball : ∀ v ∈ Metric.ball (0 : Fin 3 → ℂ) ε₀, ∀ j : Fin 3, ajInv v j ∈ Metric.ball 0 r₀
  hajInv_right : ∀ v ∈ Metric.ball (0 : Fin 3 → ℂ) ε₀, ajLoc (ajInv v) = v
  hajInv_left : ∀ v ∈ Metric.ball (0 : Fin 3 → ℂ) ε₀, ajInv (ajLoc (ajInv v)) = ajInv v

/-- Self-inverse Jacobian `J₀ = !![1, 0, -1; 0, 1, -1; 0, 0, -1]` of `ajLoc` at `0`. -/
noncomputable def ajJacEquiv : (Fin 3 → ℂ) ≃L[ℂ] (Fin 3 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![v 0 - v 2, v 1 - v 2, -v 2]
      invFun := fun v => ![v 0 - v 2, v 1 - v 2, -v 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }

theorem exists_localAJData : Nonempty LocalAJData := by
  have hQ_x1_smooth : ContDiff ℂ (⊤ : ℕ∞) (fun q : ℂ × ℂ => qfPoly 1 q.1 q.2) := by
    unfold qfPoly; fun_prop
  have hQ_y1_smooth : ContDiff ℂ (⊤ : ℕ∞) (fun q : ℂ × ℂ => qfPoly q.2 1 q.1) := by
    unfold qfPoly; fun_prop
  -- Branch 0 around P₀ = (1, 0, 0): x = 1, y = t, z = w₀(t)
  obtain ⟨rP0, δP0, w₀, hrP0, hδP0, hw0_0, hw0_prop, _, hw0_sm, _⟩ :=
    holo_implicit_branch (fun q => qfPoly 1 q.1 q.2) (fun q => qfDy 1 q.1 q.2)
      (fun q => qfDz 1 q.1 q.2) 0 0 hQ_x1_smooth hasFDerivAt_qf_x1
      (by norm_num [qfPoly]) (by norm_num [qfDz])
  -- Branch 1 around P₁ = (0, 1, 0): y = 1, z = t, x = w₁(t)
  obtain ⟨rP1, δP1, w₁, hrP1, hδP1, hw1_0, hw1_prop, _, hw1_sm, _⟩ :=
    holo_implicit_branch (fun q => qfPoly q.2 1 q.1) (fun q => qfDz q.2 1 q.1)
      (fun q => qfDx q.2 1 q.1) 0 0 hQ_y1_smooth hasFDerivAt_qf_y1
      (by norm_num [qfPoly]) (by norm_num [qfDx])
  -- Branch 2 around P₄ = (1, 1, 1): x = 1, y = 1 + t, z = w₂(1 + t)
  obtain ⟨rP4, δP4, w₂raw, hrP4, hδP4, hw2_0, hw2_prop, _, hw2_sm, _⟩ :=
    holo_implicit_branch (fun q => qfPoly 1 q.1 q.2) (fun q => qfDy 1 q.1 q.2)
      (fun q => qfDz 1 q.1 q.2) 1 1 hQ_x1_smooth hasFDerivAt_qf_x1
      (by norm_num [qfPoly]) (by norm_num [qfDz])
  let w₂ : ℂ → ℂ := fun t => w₂raw (1 + t)
  let γ : Fin 3 → ℂ → (Fin 3 → ℂ) := fun j t =>
    match j with
    | 0 => ![1, t, w₀ t]
    | 1 => ![w₁ t, 1, t]
    | 2 => ![1, 1 + t, w₂ t]
  -- Pick r₀ ≤ min(rP0, rP1, rP4, 1/4) so that:
  -- (a) det ![γ 0 (t 0), γ 1 (t 1), γ 2 (t 2)] ≠ 0,
  -- (b) γ 0, γ 1, γ 2 stay pairwise disjoint in ℙ²(ℂ) (since ‖t‖ < 1/4 and ‖w₁ t‖ < 1/4)!
  have hw0_cont : ContinuousAt w₀ 0 :=
    (hw0_sm.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hrP0))
  have hw1_cont : ContinuousAt w₁ 0 :=
    (hw1_sm.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hrP1))
  have hw2_cont : ContinuousAt w₂ 0 := by
    have hc : ContinuousAt w₂raw 1 := hw2_sm.continuousOn.continuousAt (Metric.ball_mem_nhds 1 hrP4)
    have hshift : ContinuousAt (fun t : ℂ => 1 + t) 0 := continuousAt_const.add continuousAt_id
    exact ContinuousAt.comp (g := w₂raw) (f := fun t : ℂ => 1 + t) (by simpa using hc) hshift
  have hdet_cont : ContinuousAt (fun t : Fin 3 → ℂ => (Matrix.of fun j i => γ j (t j) i).det) 0 := by
    have hcoord : ∀ j i : Fin 3, ContinuousAt (fun t : Fin 3 → ℂ => γ j (t j) i) 0 := by
      intro j i
      fin_cases j <;> fin_cases i
      · exact continuousAt_const
      · exact continuousAt_apply 0 0
      · exact ContinuousAt.comp (g := w₀) (f := fun t : Fin 3 → ℂ => t 0) hw0_cont (continuousAt_apply 0 0)
      · exact ContinuousAt.comp (g := w₁) (f := fun t : Fin 3 → ℂ => t 1) hw1_cont (continuousAt_apply 1 0)
      · exact continuousAt_const
      · exact continuousAt_apply 1 0
      · exact continuousAt_const
      · exact continuousAt_const.add (continuousAt_apply 2 0)
      · exact ContinuousAt.comp (g := w₂) (f := fun t : Fin 3 → ℂ => t 2) hw2_cont (continuousAt_apply 2 0)
    have hmat : ContinuousAt (fun t : Fin 3 → ℂ => Matrix.of fun j i => γ j (t j) i) 0 :=
      continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun i => hcoord j i
    exact (Continuous.matrix_det (continuous_id : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ => M))).continuousAt.comp hmat
  have hdet0 : (Matrix.of fun j i => γ j ((0 : Fin 3 → ℂ) j) i).det = 1 := by
    rw [Matrix.det_fin_three]
    simp [γ, w₂, hw0_0, hw1_0, hw2_0]
  have hdet_nhds : { t : Fin 3 → ℂ | (Matrix.of fun j i => γ j (t j) i).det ≠ 0 } ∈ 𝓝 (0 : Fin 3 → ℂ) :=
    hdet_cont.preimage_mem_nhds (isOpen_ne.mem_nhds (by rw [hdet0]; exact one_ne_zero))
  obtain ⟨rdet, hrdet_pos, hrdet_sub⟩ := Metric.mem_nhds_iff.mp hdet_nhds
  have hw0_nhds : { t : ℂ | ‖w₀ t‖ < (1 : ℝ) / 4 } ∈ 𝓝 (0 : ℂ) :=
    (hw0_cont.norm).preimage_mem_nhds (Iio_mem_nhds (show ‖w₀ 0‖ < (1 : ℝ) / 4 by rw [hw0_0, norm_zero]; positivity))
  have hw1_nhds : { t : ℂ | ‖w₁ t‖ < (1 : ℝ) / 4 } ∈ 𝓝 (0 : ℂ) :=
    (hw1_cont.norm).preimage_mem_nhds (Iio_mem_nhds (show ‖w₁ 0‖ < (1 : ℝ) / 4 by rw [hw1_0, norm_zero]; positivity))
  have hw2_nhds : { t : ℂ | ‖w₂ t - 1‖ < (1 : ℝ) / 4 } ∈ 𝓝 (0 : ℂ) :=
    ((hw2_cont.sub continuousAt_const).norm).preimage_mem_nhds
      (Iio_mem_nhds (show ‖w₂ 0 - 1‖ < (1 : ℝ) / 4 by simp only [w₂, add_zero, hw2_0, sub_self, norm_zero]; positivity))
  obtain ⟨r0a, hr0a, h0a⟩ := Metric.mem_nhds_iff.mp hw0_nhds
  obtain ⟨r1a, hr1a, h1a⟩ := Metric.mem_nhds_iff.mp hw1_nhds
  obtain ⟨r2a, hr2a, h2a⟩ := Metric.mem_nhds_iff.mp hw2_nhds
  let r₀ : ℝ := min (min (min rP0 rP1) (min rP4 rdet)) (min (min r0a r1a) (min r2a (1 / 4)))
  have hr₀ : 0 < r₀ := by
    dsimp [r₀]; positivity
  have hr0_le_P0 : r₀ ≤ rP0 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr0_le_P1 : r₀ ≤ rP1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hr0_le_P4 : r₀ ≤ rP4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr0_le_det : r₀ ≤ rdet := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hr0_le_0a : r₀ ≤ r0a := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hr0_le_1a : r₀ ≤ r1a := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have hr0_le_2a : r₀ ≤ r2a := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hr0_le_q : r₀ ≤ 1 / 4 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Define omegaPull j i t
  let omegaPull : Fin 3 → Fin 3 → ℂ → ℂ := fun j i t =>
    match j with
    | 0 => γ 0 t i / qfDz 1 t (w₀ t)
    | 1 => γ 1 t i / qfDx (w₁ t) 1 t
    | 2 => γ 2 t i / qfDz 1 (1 + t) (w₂ t)
  have hshift_ball : ∀ t ∈ Metric.ball (0 : ℂ) r₀, 1 + t ∈ Metric.ball (1 : ℂ) rP4 := by
    intro t ht
    rw [Metric.mem_ball] at ht ⊢
    simpa [dist_eq_norm] using lt_of_lt_of_le ht hr0_le_P4
  have hγ_smooth : ∀ (j i : Fin 3), ContDiffOn ℂ (⊤ : ℕ∞) (fun t => γ j t i) (Metric.ball 0 r₀) := by
    intro j i
    have hw0_s : ContDiffOn ℂ (⊤ : ℕ∞) w₀ (Metric.ball 0 r₀) :=
      hw0_sm.mono (Metric.ball_subset_ball hr0_le_P0)
    have hw1_s : ContDiffOn ℂ (⊤ : ℕ∞) w₁ (Metric.ball 0 r₀) :=
      hw1_sm.mono (Metric.ball_subset_ball hr0_le_P1)
    have hw2_s : ContDiffOn ℂ (⊤ : ℕ∞) w₂ (Metric.ball 0 r₀) :=
      hw2_sm.comp (contDiffOn_const.add contDiffOn_id) hshift_ball
    fin_cases j <;> fin_cases i
    · exact contDiffOn_const
    · exact contDiffOn_id
    · exact hw0_s
    · exact hw1_s
    · exact contDiffOn_const
    · exact contDiffOn_id
    · exact contDiffOn_const
    · exact contDiffOn_const.add contDiffOn_id
    · exact hw2_s
  have homega_smooth : ∀ (j i : Fin 3), ContDiffOn ℂ 1 (omegaPull j i) (Metric.ball 0 r₀) := by
    intro j i
    have hnum : ContDiffOn ℂ 1 (fun t => γ j t i) (Metric.ball 0 r₀) :=
      (hγ_smooth j i).of_le (by simp)
    fin_cases j
    · refine hnum.div ?_ (fun t ht => (hw0_prop t (Metric.ball_subset_ball hr0_le_P0 ht)).2.2)
      have hw0_1 : ContDiffOn ℂ 1 w₀ (Metric.ball 0 r₀) :=
        (hw0_sm.mono (Metric.ball_subset_ball hr0_le_P0)).of_le (by simp)
      unfold qfDz; fun_prop
    · refine hnum.div ?_ (fun t ht => (hw1_prop t (Metric.ball_subset_ball hr0_le_P1 ht)).2.2)
      have hw1_1 : ContDiffOn ℂ 1 w₁ (Metric.ball 0 r₀) :=
        (hw1_sm.mono (Metric.ball_subset_ball hr0_le_P1)).of_le (by simp)
      unfold qfDx; fun_prop
    · refine hnum.div ?_ (fun t ht => (hw2_prop (1 + t) (hshift_ball t ht)).2.2)
      have hw2_1 : ContDiffOn ℂ 1 w₂ (Metric.ball 0 r₀) :=
        (hw2_sm.comp (contDiffOn_const.add contDiffOn_id) hshift_ball).of_le (by simp)
      unfold qfDz; fun_prop
  -- Define ajLoc and prove HasStrictFDerivAt ajLoc ajJacEquiv 0
  let ajLoc : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun t i =>
    ∑ j : Fin 3, holoInt (omegaPull j i) (t j)
  have homega0 : ∀ j i : Fin 3,
      omegaPull j i 0 =
        match j, i with
        | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
        | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
        | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => -1 := by
    intro j i
    fin_cases j <;> fin_cases i <;>
      simp [omegaPull, γ, w₂, hw0_0, hw1_0, hw2_0, qfDx, qfDz] <;> norm_num
  have haj_strict : HasStrictFDerivAt ajLoc (ajJacEquiv : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) 0 := by
    have hpi : (ajJacEquiv : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)) =
        ContinuousLinearMap.pi
          (fun i => ∑ j : Fin 3, omegaPull j i 0 • ContinuousLinearMap.proj (R := ℂ) j) := by
      ext v i
      fin_cases i <;> simp [ajJacEquiv, Fin.sum_univ_three, homega0] <;> ring
    rw [hpi, hasStrictFDerivAt_pi]
    intro i
    refine HasStrictFDerivAt.sum (𝕜 := ℂ) (u := Finset.univ)
      (A := fun j (t : Fin 3 → ℂ) => holoInt (omegaPull j i) (t j))
      (A' := fun j => omegaPull j i 0 • ContinuousLinearMap.proj (R := ℂ) j) fun j _ => ?_
    have hd := (holoInt_hasStrictDerivAt (homega_smooth j i) (Metric.mem_ball_self hr₀)).hasStrictFDerivAt
    have hproj : HasStrictFDerivAt (fun t : Fin 3 → ℂ => t j)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).hasStrictFDerivAt
    have hcomp := HasStrictFDerivAt.comp (f := fun t : Fin 3 → ℂ => t j)
      (g := holoInt (omegaPull j i)) (0 : Fin 3 → ℂ) hd hproj
    convert hcomp using 1
    ext v; simp [mul_comm]
  let hAJ := haj_strict.toOpenPartialHomeomorph ajLoc
  have h0_src : (0 : Fin 3 → ℂ) ∈ hAJ.source := haj_strict.mem_toOpenPartialHomeomorph_source
  have haj0 : ajLoc 0 = 0 := by ext i; simp [ajLoc, holoInt_zero]
  have h0_tgt : (0 : Fin 3 → ℂ) ∈ hAJ.target := haj0 ▸ hAJ.map_source h0_src
  have hinv_cont : ContinuousAt hAJ.symm 0 :=
    hAJ.continuousOn_invFun.continuousAt (hAJ.open_target.mem_nhds h0_tgt)
  have hinv0 : hAJ.symm 0 = 0 := by
    have := hAJ.left_inv h0_src
    change hAJ.symm (ajLoc 0) = 0 at this
    rwa [haj0] at this
  have hnhds_inv : hAJ.target ∩ hAJ.symm ⁻¹' Metric.ball (0 : Fin 3 → ℂ) r₀ ∈ 𝓝 (0 : Fin 3 → ℂ) :=
    Filter.inter_mem (hAJ.open_target.mem_nhds h0_tgt)
      (hinv_cont.preimage_mem_nhds (by rw [hinv0]; exact Metric.ball_mem_nhds 0 hr₀))
  obtain ⟨ε₀, hε₀, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds_inv
  refine ⟨⟨r₀, hr₀, ε₀, hε₀, γ, ?_, ?_, hγ_smooth, ?_, ?_, ?_, omegaPull, homega_smooth,
    ajLoc, fun _ _ => rfl, hAJ.symm, hinv0, ?_, ?_, ?_⟩⟩
  · exact ⟨by ext i; fin_cases i <;> simp [γ, hw0_0],
      by ext i; fin_cases i <;> simp [γ, hw1_0],
      by ext i; fin_cases i <;> simp [γ, w₂, hw2_0]⟩
  · intro j t ht
    fin_cases j
    · exact (hw0_prop t (Metric.ball_subset_ball hr0_le_P0 ht)).1
    · exact (hw1_prop t (Metric.ball_subset_ball hr0_le_P1 ht)).1
    · exact (hw2_prop (1 + t) (hshift_ball t ht)).1
  · intro t ht
    have hball : t ∈ Metric.ball (0 : Fin 3 → ℂ) rdet := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hrdet_pos]
      intro j
      exact lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using ht j) hr0_le_det
    exact hrdet_sub hball
  · intro j t₁ t₂ ht₁ ht₂ ⟨c, hc, heq⟩
    fin_cases j
    · have h0 : (1 : ℂ) = c * 1 := congrFun heq 0
      have h1 : t₁ = c * t₂ := congrFun heq 1
      have hc1 : c = 1 := by linear_combination -h0
      rw [hc1, one_mul] at h1; exact h1
    · have h1 : (1 : ℂ) = c * 1 := congrFun heq 1
      have h2 : t₁ = c * t₂ := congrFun heq 2
      have hc1 : c = 1 := by linear_combination -h1
      rw [hc1, one_mul] at h2; exact h2
    · have h0 : (1 : ℂ) = c * 1 := congrFun heq 0
      have h1 : 1 + t₁ = c * (1 + t₂) := congrFun heq 1
      have hc1 : c = 1 := by linear_combination -h0
      rw [hc1, one_mul] at h1; linear_combination h1
  · intro j₁ j₂ hne t₁ t₂ ht₁ ht₂ ⟨c, _, heq⟩
    have ht1_q : ‖t₁‖ < 1 / 4 := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using ht₁) hr0_le_q
    have ht2_q : ‖t₂‖ < 1 / 4 := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using ht₂) hr0_le_q
    have hw0_1 : ‖w₀ t₁‖ < 1 / 4 := h0a (Metric.ball_subset_ball hr0_le_0a ht₁)
    have hw0_2 : ‖w₀ t₂‖ < 1 / 4 := h0a (Metric.ball_subset_ball hr0_le_0a ht₂)
    have hw1_1 : ‖w₁ t₁‖ < 1 / 4 := h1a (Metric.ball_subset_ball hr0_le_1a ht₁)
    have hw1_2 : ‖w₁ t₂‖ < 1 / 4 := h1a (Metric.ball_subset_ball hr0_le_1a ht₂)
    have hw2_1 : ‖w₂ t₁ - 1‖ < 1 / 4 := h2a (Metric.ball_subset_ball hr0_le_2a ht₁)
    have hw2_2 : ‖w₂ t₂ - 1‖ < 1 / 4 := h2a (Metric.ball_subset_ball hr0_le_2a ht₂)
    fin_cases j₁ <;> fin_cases j₂
    · exact hne rfl
    · have h0 : (1 : ℂ) = c * w₁ t₂ := congrFun heq 0
      have h1 : t₁ = c * 1 := congrFun heq 1
      have hprod : (1 : ℂ) = t₁ * w₁ t₂ := by linear_combination h0 - h1 * w₁ t₂
      have hnorm := congrArg norm hprod
      rw [norm_one, norm_mul] at hnorm
      nlinarith [norm_nonneg t₁, norm_nonneg (w₁ t₂)]
    · have h0 : (1 : ℂ) = c * 1 := congrFun heq 0
      have h1 : t₁ = c * (1 + t₂) := congrFun heq 1
      have hc1 : c = 1 := by linear_combination -h0
      rw [hc1, one_mul] at h1
      have hsub : (1 : ℂ) = t₁ - t₂ := by linear_combination -h1
      have htri : ‖(1 : ℂ)‖ ≤ ‖t₁‖ + ‖t₂‖ := by rw [hsub]; exact norm_sub_le t₁ t₂
      rw [norm_one] at htri; linarith
    · have h0 : w₁ t₁ = c * 1 := congrFun heq 0
      have h1 : (1 : ℂ) = c * t₂ := congrFun heq 1
      have hprod : (1 : ℂ) = w₁ t₁ * t₂ := by linear_combination h1 - h0 * t₂
      have hnorm := congrArg norm hprod
      rw [norm_one, norm_mul] at hnorm
      nlinarith [norm_nonneg (w₁ t₁), norm_nonneg t₂]
    · exact hne rfl
    · have h0 : w₁ t₁ = c * 1 := congrFun heq 0
      have h1 : (1 : ℂ) = c * (1 + t₂) := congrFun heq 1
      have hprod : (1 : ℂ) = w₁ t₁ * (1 + t₂) := by linear_combination h1 - h0 * (1 + t₂)
      have hnorm := congrArg norm hprod
      rw [norm_one, norm_mul] at hnorm
      have hle : ‖1 + t₂‖ ≤ 1 + ‖t₂‖ := by simpa [norm_one] using norm_add_le (1 : ℂ) t₂
      nlinarith [norm_nonneg (w₁ t₁), norm_nonneg (1 + t₂)]
    · have h0 : (1 : ℂ) = c * 1 := congrFun heq 0
      have h1 : 1 + t₁ = c * t₂ := congrFun heq 1
      have hc1 : c = 1 := by linear_combination -h0
      rw [hc1, one_mul] at h1
      have hsub : (1 : ℂ) = t₂ - t₁ := by linear_combination h1
      have htri : ‖(1 : ℂ)‖ ≤ ‖t₂‖ + ‖t₁‖ := by rw [hsub]; exact norm_sub_le t₂ t₁
      rw [norm_one] at htri; linarith
    · have h0 : (1 : ℂ) = c * w₁ t₂ := congrFun heq 0
      have h1 : 1 + t₁ = c * 1 := congrFun heq 1
      have hprod : (1 : ℂ) = (1 + t₁) * w₁ t₂ := by linear_combination h0 - h1 * w₁ t₂
      have hnorm := congrArg norm hprod
      rw [norm_one, norm_mul] at hnorm
      have hle : ‖1 + t₁‖ ≤ 1 + ‖t₁‖ := by simpa [norm_one] using norm_add_le (1 : ℂ) t₁
      nlinarith [norm_nonneg (w₁ t₂), norm_nonneg (1 + t₁)]
    · exact hne rfl
  · intro v hv j
    have hb : hAJ.symm v ∈ Metric.ball (0 : Fin 3 → ℂ) r₀ := (hε_sub hv).2
    rw [Metric.mem_ball, dist_zero_right] at hb ⊢
    exact lt_of_le_of_lt (norm_le_pi_norm (hAJ.symm v) j) hb
  · intro v hv
    exact hAJ.right_inv (hε_sub hv).1
  · intro v hv
    change hAJ.symm (hAJ (hAJ.symm v)) = hAJ.symm v
    rw [hAJ.right_inv (hε_sub hv).1]

end BdmtvSplitCartan13.Stage3

end MergedPart2

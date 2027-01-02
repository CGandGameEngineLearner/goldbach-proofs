import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralHerm

/-
Finite-group unitary representations over C, Schur lemmas, orthogonal isotypic
decomposition, and Peter-Weyl completeness for FerroCoolingBridgeWindow.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Matrix
open scoped Classical ComplexOrder

/-- A finite-dimensional complex unitary matrix representation of a group `G`. -/
structure URep (G : Type*) [Group G] where
  dim : ℕ
  dim_pos : 0 < dim
  mat : G → Matrix (Fin dim) (Fin dim) ℂ
  map_one : mat 1 = 1
  map_mul : ∀ g h : G, mat (g * h) = mat g * mat h
  unitary : ∀ g : G, (mat g)ᴴ * mat g = 1

namespace URep

variable {G : Type*} [Group G]

lemma mat_mul_conjTranspose (ρ : URep G) (g : G) : ρ.mat g * (ρ.mat g)ᴴ = 1 :=
  mul_eq_one_comm.mp (ρ.unitary g)

lemma mat_inv (ρ : URep G) (g : G) : ρ.mat g⁻¹ = (ρ.mat g)ᴴ := by
  have h1 : (ρ.mat g)ᴴ * ρ.mat g = 1 := ρ.unitary g
  have h2 : ρ.mat g * ρ.mat g⁻¹ = 1 := by rw [← ρ.map_mul, mul_inv_cancel, ρ.map_one]
  calc ρ.mat g⁻¹ = 1 * ρ.mat g⁻¹ := (Matrix.one_mul _).symm
    _ = ((ρ.mat g)ᴴ * ρ.mat g) * ρ.mat g⁻¹ := by rw [h1]
    _ = (ρ.mat g)ᴴ * (ρ.mat g * ρ.mat g⁻¹) := Matrix.mul_assoc _ _ _
    _ = (ρ.mat g)ᴴ := by rw [h2, Matrix.mul_one]

/-- Linear action of `ρ` on `EuclideanSpace ℂ (Fin ρ.dim)`. -/
def actLin (ρ : URep G) (g : G) :
    EuclideanSpace ℂ (Fin ρ.dim) →ₗ[ℂ] EuclideanSpace ℂ (Fin ρ.dim) :=
  (WithLp.linearEquiv 2 ℂ (Fin ρ.dim → ℂ)).symm.toLinearMap.comp
    ((Matrix.mulVecLin (ρ.mat g)).comp (WithLp.linearEquiv 2 ℂ (Fin ρ.dim → ℂ)).toLinearMap)

lemma actLin_ofLp (ρ : URep G) (g : G) (v : EuclideanSpace ℂ (Fin ρ.dim)) :
    (ρ.actLin g v).ofLp = ρ.mat g *ᵥ v.ofLp := rfl

lemma actLin_one (ρ : URep G) (v : EuclideanSpace ℂ (Fin ρ.dim)) :
    ρ.actLin 1 v = v := by
  ext i; simp [actLin_ofLp, ρ.map_one]

lemma actLin_mul (ρ : URep G) (g h : G) (v : EuclideanSpace ℂ (Fin ρ.dim)) :
    ρ.actLin (g * h) v = ρ.actLin g (ρ.actLin h v) := by
  ext i
  change (ρ.mat (g * h) *ᵥ v.ofLp) i = (ρ.mat g *ᵥ (ρ.mat h *ᵥ v.ofLp)) i
  rw [ρ.map_mul, Matrix.mulVec_mulVec]

lemma actLin_inner (ρ : URep G) (g : G) (u v : EuclideanSpace ℂ (Fin ρ.dim)) :
    inner ℂ (ρ.actLin g u) (ρ.actLin g v) = inner ℂ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, dotProduct_comm v.ofLp]
  change star (ρ.mat g *ᵥ u.ofLp) ⬝ᵥ (ρ.mat g *ᵥ v.ofLp) = star u.ofLp ⬝ᵥ v.ofLp
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ρ.unitary g,
    Matrix.vecMul_one]

/-- Irreducibility of a unitary representation. -/
def IsIrred (ρ : URep G) : Prop :=
  ∀ W : Submodule ℂ (EuclideanSpace ℂ (Fin ρ.dim)),
    (∀ g : G, ∀ v ∈ W, ρ.actLin g v ∈ W) → W = ⊥ ∨ W = ⊤

/-- Unitary equivalence of two representations. -/
def EquivRep (ρ₁ ρ₂ : URep G) : Prop :=
  ∃ U : Matrix (Fin ρ₂.dim) (Fin ρ₁.dim) ℂ,
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ g : G, U * ρ₁.mat g = ρ₂.mat g * U

lemma EquivRep.refl (ρ : URep G) : EquivRep ρ ρ :=
  ⟨1, by simp, by simp, fun _ => by simp⟩

lemma EquivRep.symm {ρ₁ ρ₂ : URep G} (h : EquivRep ρ₁ ρ₂) : EquivRep ρ₂ ρ₁ := by
  obtain ⟨U, hU1, hU2, hint⟩ := h
  refine ⟨Uᴴ, by simpa using hU2, by simpa using hU1, fun g => ?_⟩
  have h1 := congrArg (fun M => Uᴴ * M * Uᴴ) (hint g)
  rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
    Matrix.mul_assoc Uᴴ, Matrix.mul_assoc (ρ₂.mat g), hU2, Matrix.mul_one] at h1
  exact h1.symm

lemma EquivRep.trans {ρ₁ ρ₂ ρ₃ : URep G} (h12 : EquivRep ρ₁ ρ₂) (h23 : EquivRep ρ₂ ρ₃) :
    EquivRep ρ₁ ρ₃ := by
  obtain ⟨U, hU1, hU2, hintU⟩ := h12
  obtain ⟨V, hV1, hV2, hintV⟩ := h23
  refine ⟨V * U, ?_, ?_, fun g => ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV1, Matrix.one_mul, hU1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU2, Matrix.one_mul, hV2]
  · rw [Matrix.mul_assoc, hintU g, ← Matrix.mul_assoc, hintV g, Matrix.mul_assoc]

lemma EquivRep.dim_eq {ρ₁ ρ₂ : URep G} (h : EquivRep ρ₁ ρ₂) : ρ₁.dim = ρ₂.dim := by
  obtain ⟨U, hU1, hU2, _⟩ := h
  have h1 : (Uᴴ * U).trace = (ρ₁.dim : ℂ) := by rw [hU1]; simp
  have h2 : (U * Uᴴ).trace = (ρ₂.dim : ℂ) := by rw [hU2]; simp
  rw [Matrix.trace_mul_comm] at h1
  have h3 : (ρ₁.dim : ℂ) = (ρ₂.dim : ℂ) := h1.symm.trans h2
  exact Nat.cast_injective h3

lemma EquivRep.isIrred {ρ₁ ρ₂ : URep G} (h : EquivRep ρ₁ ρ₂) (hirr : IsIrred ρ₁) :
    IsIrred ρ₂ := by
  obtain ⟨U, hU1, hU2, hint⟩ := h
  intro W hW
  let φ : EuclideanSpace ℂ (Fin ρ₁.dim) →ₗ[ℂ] EuclideanSpace ℂ (Fin ρ₂.dim) :=
    (WithLp.linearEquiv 2 ℂ (Fin ρ₂.dim → ℂ)).symm.toLinearMap.comp
      ((Matrix.mulVecLin U).comp (WithLp.linearEquiv 2 ℂ (Fin ρ₁.dim → ℂ)).toLinearMap)
  let ψ : EuclideanSpace ℂ (Fin ρ₂.dim) →ₗ[ℂ] EuclideanSpace ℂ (Fin ρ₁.dim) :=
    (WithLp.linearEquiv 2 ℂ (Fin ρ₁.dim → ℂ)).symm.toLinearMap.comp
      ((Matrix.mulVecLin Uᴴ).comp (WithLp.linearEquiv 2 ℂ (Fin ρ₂.dim → ℂ)).toLinearMap)
  have hφψ : ∀ w, φ (ψ w) = w := fun w => by
    ext i; change (U *ᵥ (Uᴴ *ᵥ w.ofLp)) i = w.ofLp i
    rw [Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
  have hψφ : ∀ v, ψ (φ v) = v := fun v => by
    ext i; change (Uᴴ *ᵥ (U *ᵥ v.ofLp)) i = v.ofLp i
    rw [Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
  have hφ_act : ∀ g v, φ (ρ₁.actLin g v) = ρ₂.actLin g (φ v) := fun g v => by
    ext i; change (U *ᵥ (ρ₁.mat g *ᵥ v.ofLp)) i = (ρ₂.mat g *ᵥ (U *ᵥ v.ofLp)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hint g]
  let W₁ : Submodule ℂ (EuclideanSpace ℂ (Fin ρ₁.dim)) := W.comap φ
  have hW₁_inv : ∀ g v, v ∈ W₁ → ρ₁.actLin g v ∈ W₁ := fun g v hv => by
    change φ (ρ₁.actLin g v) ∈ W
    rw [hφ_act]; exact hW g (φ v) hv
  rcases hirr W₁ hW₁_inv with hbot | htop
  · left
    rw [Submodule.eq_bot_iff]
    intro w hw
    have h1 : ψ w ∈ W₁ := by change φ (ψ w) ∈ W; rw [hφψ]; exact hw
    rw [hbot, Submodule.mem_bot] at h1
    rw [← hφψ w, h1, map_zero]
  · right
    rw [Submodule.eq_top_iff']
    intro w
    have h1 : ψ w ∈ W₁ := by rw [htop]; trivial
    change φ (ψ w) ∈ W at h1
    rwa [hφψ] at h1

/-- Schur's Lemma for endomorphisms of an irreducible complex representation. -/
theorem schur_end {ρ : URep G} (hirr : IsIrred ρ)
    (T : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) (hT : ∀ g : G, T * ρ.mat g = ρ.mat g * T) :
    ∃ c : ℂ, T = c • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) := by
  have : Nonempty (Fin ρ.dim) := ⟨⟨0, ρ.dim_pos⟩⟩
  have : Nontrivial (EuclideanSpace ℂ (Fin ρ.dim)) :=
    ⟨⟨WithLp.toLp 2 (Pi.single ⟨0, ρ.dim_pos⟩ (1 : ℂ)), 0, fun h => by
      have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin ρ.dim) => v.ofLp ⟨0, ρ.dim_pos⟩) h
      simp at h0⟩⟩
  let f : Module.End ℂ (EuclideanSpace ℂ (Fin ρ.dim)) :=
    (WithLp.linearEquiv 2 ℂ (Fin ρ.dim → ℂ)).symm.toLinearMap.comp
      ((Matrix.mulVecLin T).comp (WithLp.linearEquiv 2 ℂ (Fin ρ.dim → ℂ)).toLinearMap)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin ρ.dim)) := f.eigenspace c
  have hW_ne : W ≠ ⊥ := hc
  have hW_inv : ∀ g v, v ∈ W → ρ.actLin g v ∈ W := by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hv' : T *ᵥ v.ofLp = c • v.ofLp := congr_arg WithLp.ofLp hv
    ext i
    change (T *ᵥ (ρ.mat g *ᵥ v.ofLp)) i = c * (ρ.mat g *ᵥ v.ofLp) i
    rw [Matrix.mulVec_mulVec, hT g, ← Matrix.mulVec_mulVec, hv', Matrix.mulVec_smul]
    simp
  have hW_top : W = ⊤ := (hirr W hW_inv).resolve_left hW_ne
  refine ⟨c, ?_⟩
  ext i j
  have hj : WithLp.toLp 2 (Pi.single j (1 : ℂ)) ∈ W := by rw [hW_top]; trivial
  rw [Module.End.mem_eigenspace_iff] at hj
  have h1 := congr_arg (fun v : EuclideanSpace ℂ (Fin ρ.dim) => v.ofLp i) hj
  change (T *ᵥ (Pi.single j (1 : ℂ) : Fin ρ.dim → ℂ)) i =
    c * (Pi.single j (1 : ℂ) : Fin ρ.dim → ℂ) i at h1
  have h2 : (T *ᵥ (Pi.single j (1 : ℂ) : Fin ρ.dim → ℂ)) i = T i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [h2] at h1
  by_cases hij : i = j
  · subst hij; simp [h1]
  · simp [h1, hij]

/-- Schur's Lemma for intertwiners between non-isomorphic irreps. -/
theorem schur_hom_zero {ρ₁ ρ₂ : URep G} (h₁ : IsIrred ρ₁) (h₂ : IsIrred ρ₂)
    (hne : ¬ EquivRep ρ₁ ρ₂)
    (T : Matrix (Fin ρ₂.dim) (Fin ρ₁.dim) ℂ) (hT : ∀ g : G, T * ρ₁.mat g = ρ₂.mat g * T) :
    T = 0 := by
  by_contra hTne
  have hTT_comm : ∀ g : G, (Tᴴ * T) * ρ₁.mat g = ρ₁.mat g * (Tᴴ * T) := by
    intro g
    have hTstar : Tᴴ * ρ₂.mat g = ρ₁.mat g * Tᴴ := by
      have h1 := congrArg Matrix.conjTranspose (hT g⁻¹)
      simp only [Matrix.conjTranspose_mul, ρ₁.mat_inv, ρ₂.mat_inv,
        Matrix.conjTranspose_conjTranspose] at h1
      exact h1.symm
    rw [Matrix.mul_assoc, hT g, ← Matrix.mul_assoc, hTstar, Matrix.mul_assoc]
  obtain ⟨c, hc⟩ := schur_end h₁ (Tᴴ * T) hTT_comm
  have hc_pos : 0 < hsNormSq T := lt_of_le_of_ne (hsNormSq_nonneg T) (fun h => hTne ((hsNormSq_eq_zero_iff T).mp h.symm))
  have htr : (Tᴴ * T).trace = (hsNormSq T : ℂ) := hsNormSq_eq_trace_conjTranspose_mul T
  have htr2 : (Tᴴ * T).trace = c * (ρ₁.dim : ℂ) := by rw [hc]; simp
  have hd_pos : (0 : ℝ) < (ρ₁.dim : ℝ) := by exact_mod_cast ρ₁.dim_pos
  let r : ℝ := Real.sqrt (hsNormSq T / (ρ₁.dim : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hc_pos hd_pos)
  have hc_eq : c = ((r ^ 2 : ℝ) : ℂ) := by
    have h1 : c = (hsNormSq T : ℂ) / (ρ₁.dim : ℂ) := by
      rw [← htr, htr2, mul_div_cancel_right₀ _ (by exact_mod_cast hd_pos.ne')]
    rw [h1, Real.sq_sqrt (div_pos hc_pos hd_pos).le, Complex.ofReal_div, Complex.ofReal_natCast]
  let U : Matrix (Fin ρ₂.dim) (Fin ρ₁.dim) ℂ := ((r⁻¹ : ℝ) : ℂ) • T
  have hU1 : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, hc, hc_eq]
    have hmul : ((r⁻¹ : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * ((r ^ 2 : ℝ) : ℂ)) = 1 := by
      norm_cast; field_simp [hr_pos.ne']
    rw [hmul, one_smul]
  have hU_comm : ∀ g : G, U * ρ₁.mat g = ρ₂.mat g * U := fun g => by
    simp only [U, Matrix.smul_mul, Matrix.mul_smul, hT g]
  have hUU_comm : ∀ g : G, (U * Uᴴ) * ρ₂.mat g = ρ₂.mat g * (U * Uᴴ) := by
    intro g
    have hUstar : Uᴴ * ρ₂.mat g = ρ₁.mat g * Uᴴ := by
      have h1 := congrArg Matrix.conjTranspose (hU_comm g⁻¹)
      simp only [Matrix.conjTranspose_mul, ρ₁.mat_inv, ρ₂.mat_inv,
        Matrix.conjTranspose_conjTranspose] at h1
      exact h1.symm
    rw [Matrix.mul_assoc, hUstar, ← Matrix.mul_assoc, hU_comm g, Matrix.mul_assoc]
  obtain ⟨c₂, hc₂⟩ := schur_end h₂ (U * Uᴴ) hUU_comm
  have hidem : (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
  have hc₂_sq : c₂ * c₂ = c₂ := by
    have h1 := congrArg (fun M : Matrix (Fin ρ₂.dim) (Fin ρ₂.dim) ℂ => M ⟨0, ρ₂.dim_pos⟩ ⟨0, ρ₂.dim_pos⟩) hidem
    simp only [hc₂, Matrix.mul_smul, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
    exact h1
  have hc₂_ne : c₂ ≠ 0 := by
    intro h0
    have htrU : (U * Uᴴ).trace = (ρ₁.dim : ℂ) := by
      rw [Matrix.trace_mul_comm, hU1]; simp
    rw [hc₂, h0, zero_smul, Matrix.trace_zero] at htrU
    have : (ρ₁.dim : ℂ) ≠ 0 := by exact_mod_cast ρ₁.dim_pos.ne'
    exact this htrU.symm
  have hc₂_one : c₂ = 1 := mul_right_cancel₀ hc₂_ne (by rw [hc₂_sq, one_mul])
  rw [hc₂_one, one_smul] at hc₂
  exact hne ⟨U, hU1, hc₂, hU_comm⟩

/-- Group average of conjugation on an irreducible representation is a scalar matrix. -/
theorem schur_group_avg [Fintype G] {ρ : URep G} (hirr : IsIrred ρ)
    (A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :
    ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) • ∑ g : G, (ρ.mat g)ᴴ * A * ρ.mat g =
      (A.trace / (ρ.dim : ℂ)) • (1 : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) := by
  let M : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ :=
    ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) • ∑ g : G, (ρ.mat g)ᴴ * A * ρ.mat g
  have hcomm : ∀ h : G, M * ρ.mat h = ρ.mat h * M := by
    intro h
    simp only [M, Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
    congr 1
    let e : G ≃ G := Equiv.mulRight h
    refine Fintype.sum_equiv e _ _ fun g => ?_
    simp only [e, Equiv.coe_mulRight, ρ.map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ρ.mat h) (ρ.mat h)ᴴ, ρ.mat_mul_conjTranspose, Matrix.one_mul]
  obtain ⟨c, hc⟩ := schur_end hirr M hcomm
  have htr1 : M.trace = A.trace := by
    simp only [M, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    have hterm : ∀ g : G, ((ρ.mat g)ᴴ * A * ρ.mat g).trace = A.trace := fun g => by
      rw [Matrix.trace_mul_cycle, ρ.mat_mul_conjTranspose g, Matrix.one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    push_cast; field_simp [hG]
  have htr2 : M.trace = c * (ρ.dim : ℂ) := by rw [hc]; simp
  have hd : (ρ.dim : ℂ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  have hc_eq : c = A.trace / (ρ.dim : ℂ) := by
    rw [← htr1, htr2, mul_div_cancel_right₀ _ hd]
  change M = _
  rw [hc, hc_eq]

/-- Normalized matrix entry function `π ↦ √(d_ρ) * tr(A * ρ(π)ᴴ)`. -/
def matEntry (ρ : URep G) (A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) (π : G) : ℂ :=
  ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) * (A * (ρ.mat π)ᴴ).trace

lemma matEntry_add (ρ : URep G) (A B : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) (π : G) :
    matEntry ρ (A + B) π = matEntry ρ A π + matEntry ρ B π := by
  simp [matEntry, Matrix.add_mul, Matrix.trace_add, mul_add]

lemma matEntry_smul (ρ : URep G) (c : ℂ) (A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) (π : G) :
    matEntry ρ (c • A) π = c * matEntry ρ A π := by
  simp [matEntry, Matrix.trace_smul]; ring

lemma matEntry_sum {ι : Type*} (ρ : URep G) (s : Finset ι)
    (A : ι → Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) (π : G) :
    matEntry ρ (∑ i ∈ s, A i) π = ∑ i ∈ s, matEntry ρ (A i) π := by
  simp [matEntry, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]

lemma matEntry_conj (ρ : URep G) (A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) (γ π : G) :
    matEntry ρ A (γ * π * γ⁻¹) = matEntry ρ ((ρ.mat γ)ᴴ * A * ρ.mat γ) π := by
  unfold matEntry
  congr 1
  rw [ρ.map_mul, ρ.map_mul, ρ.mat_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm _ (ρ.mat γ)ᴴ]
  simp only [Matrix.mul_assoc]

lemma matEntry_mul_right (ρ : URep G) (A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) (π W : G) :
    matEntry ρ A (π * W) = matEntry ρ (A * (ρ.mat W)ᴴ) π := by
  unfold matEntry
  congr 1
  rw [ρ.map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma matEntry_mul_left (ρ : URep G) (A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) (τ π : G) :
    matEntry ρ A (τ * π) = matEntry ρ ((ρ.mat τ)ᴴ * A) π := by
  unfold matEntry
  congr 1
  rw [ρ.map_mul, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    Matrix.mul_assoc]

/-- Schur orthogonality on a single irrep. -/
theorem schur_orth_same [Fintype G] {ρ : URep G} (hirr : IsIrred ρ)
    (A B : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :
    ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
      ∑ π : G, star (matEntry ρ A π) * matEntry ρ B π = (Aᴴ * B).trace := by
  have hstar : ∀ π : G, star (matEntry ρ A π) =
      ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) * (ρ.mat π * Aᴴ).trace := fun π => by
    unfold matEntry
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hsqrt : (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ)) * (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ)) =
      (ρ.dim : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  simp_rw [hstar, matEntry]
  have hrew : ∀ π : G,
      ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) * (ρ.mat π * Aᴴ).trace *
        (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) * (B * (ρ.mat π)ᴴ).trace) =
      (ρ.dim : ℂ) * ((ρ.mat π * Aᴴ).trace * (B * (ρ.mat π)ᴴ).trace) := fun π => by
    calc _ = (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) * ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ)) *
          ((ρ.mat π * Aᴴ).trace * (B * (ρ.mat π)ᴴ).trace) := by ring
      _ = _ := by rw [hsqrt]
  simp_rw [hrew, ← Finset.mul_sum]
  have hE : ∀ i j : Fin ρ.dim,
      ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
        ∑ π : G, (ρ.mat π * Aᴴ) i i * (B * (ρ.mat π)ᴴ) j j =
      ((B * Aᴴ) j i / (ρ.dim : ℂ)) * (if i = j then (1 : ℂ) else 0) := by
    intro i j
    let Eij : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := Matrix.of fun a b => if a = i ∧ b = j then 1 else 0
    have havg := schur_group_avg hirr (Aᴴ * Eij * B)
    have h1 := congrArg (fun M : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ => M i j) havg
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.one_apply] at h1
    have hlhs : ∑ π : G, ((ρ.mat π)ᴴ * (Aᴴ * Eij * B) * ρ.mat π) i j =
        ∑ π : G, (ρ.mat π * Aᴴ) i i * (B * (ρ.mat π)ᴴ) j j := by
      let e : G ≃ G := Equiv.inv G
      refine (Fintype.sum_equiv e _ _ fun π => ?_).symm
      simp only [e, Equiv.inv_apply, ρ.mat_inv, Matrix.conjTranspose_conjTranspose]
      have hprod : ((ρ.mat π * Aᴴ) * Eij * (B * (ρ.mat π)ᴴ)) i j =
          (ρ.mat π * (Aᴴ * Eij * B) * (ρ.mat π)ᴴ) i j := by
        simp only [Matrix.mul_assoc]
      rw [← hprod]
      have hM : ∀ (P Q : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ),
          (P * Eij * Q) i j = P i i * Q j j := fun P Q => by
        simp only [Matrix.mul_apply, Eij, Matrix.of_apply]
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro a _ ha; simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb
          have hz : ∑ a : Fin ρ.dim, P i a * (if a = i ∧ b = j then (1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun a _ => by simp [hb]
          rw [hz, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact (hM (ρ.mat π * Aᴴ) (B * (ρ.mat π)ᴴ)).symm
    have hrhs_tr : (Aᴴ * Eij * B).trace = (B * Aᴴ) j i := by
      rw [Matrix.trace_mul_comm _ B, ← Matrix.mul_assoc]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Eij, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        refine Finset.sum_eq_zero fun a _ => by simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, hrhs_tr] at h1
    exact h1
  have hsum_tr :
      ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
        ∑ π : G, (ρ.mat π * Aᴴ).trace * (B * (ρ.mat π)ᴴ).trace =
      (Aᴴ * B).trace / (ρ.dim : ℂ) := by
    have hexp : ∀ π : G, (ρ.mat π * Aᴴ).trace * (B * (ρ.mat π)ᴴ).trace =
        ∑ i : Fin ρ.dim, ∑ j : Fin ρ.dim, (ρ.mat π * Aᴴ) i i * (B * (ρ.mat π)ᴴ) j j := fun π => by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hcomm : (∑ i : Fin ρ.dim, ∑ π : G, ∑ j : Fin ρ.dim, (ρ.mat π * Aᴴ) i i * (B * (ρ.mat π)ᴴ) j j) =
        ∑ i : Fin ρ.dim, ∑ j : Fin ρ.dim, ∑ π : G, (ρ.mat π * Aᴴ) i i * (B * (ρ.mat π)ᴴ) j j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm, Finset.mul_sum]
    have hstep : ∀ i : Fin ρ.dim,
        ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
          ∑ j : Fin ρ.dim, ∑ π : G, (ρ.mat π * Aᴴ) i i * (B * (ρ.mat π)ᴴ) j j =
        (B * Aᴴ) i i / (ρ.dim : ℂ) := fun i => by
      rw [Finset.mul_sum]
      simp_rw [hE i]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hstep, ← Finset.sum_div]
    rw [Matrix.trace_mul_comm Aᴴ B]
    rfl
  have hd : (ρ.dim : ℂ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
  calc ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
        ((ρ.dim : ℂ) * ∑ π : G, (ρ.mat π * Aᴴ).trace * (B * (ρ.mat π)ᴴ).trace)
      = (ρ.dim : ℂ) * (((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
          ∑ π : G, (ρ.mat π * Aᴴ).trace * (B * (ρ.mat π)ᴴ).trace) := by ring
    _ = (ρ.dim : ℂ) * ((Aᴴ * B).trace / (ρ.dim : ℂ)) := by rw [hsum_tr]
    _ = (Aᴴ * B).trace := mul_div_cancel₀ _ hd

/-- Schur orthogonality between non-isomorphic irreps. -/
theorem schur_orth_ne [Fintype G] {ρ₁ ρ₂ : URep G} (h₁ : IsIrred ρ₁) (h₂ : IsIrred ρ₂)
    (hne : ¬ EquivRep ρ₁ ρ₂)
    (A : Matrix (Fin ρ₁.dim) (Fin ρ₁.dim) ℂ) (B : Matrix (Fin ρ₂.dim) (Fin ρ₂.dim) ℂ) :
    ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
      ∑ π : G, star (matEntry ρ₁ A π) * matEntry ρ₂ B π = 0 := by
  have hstar : ∀ π : G, star (matEntry ρ₁ A π) =
      ((Real.sqrt (ρ₁.dim : ℝ) : ℝ) : ℂ) * (ρ₁.mat π * Aᴴ).trace := fun π => by
    unfold matEntry
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp_rw [hstar, matEntry]
  have hE : ∀ (i : Fin ρ₁.dim) (j : Fin ρ₂.dim),
      ∑ π : G, (ρ₁.mat π * Aᴴ) i i * (B * (ρ₂.mat π)ᴴ) j j = 0 := by
    intro i j
    let Eij : Matrix (Fin ρ₁.dim) (Fin ρ₂.dim) ℂ := Matrix.of fun a b => if a = i ∧ b = j then 1 else 0
    let T : Matrix (Fin ρ₁.dim) (Fin ρ₂.dim) ℂ :=
      ∑ π : G, ρ₁.mat π * (Aᴴ * Eij * B) * (ρ₂.mat π)ᴴ
    have hT_comm : ∀ h : G, T * ρ₂.mat h = ρ₁.mat h * T := by
      intro h
      dsimp only [T]
      rw [Matrix.sum_mul, Matrix.mul_sum]
      let e : G ≃ G := Equiv.mulLeft h⁻¹
      refine Fintype.sum_equiv e _ _ fun π => ?_
      simp only [e, Equiv.coe_mulLeft, ρ₁.map_mul, ρ₂.map_mul, ρ₁.mat_inv, ρ₂.mat_inv,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ρ₁.mat h) (ρ₁.mat h)ᴴ, ρ₁.mat_mul_conjTranspose, Matrix.one_mul]
    have hT0 : T = 0 := schur_hom_zero h₂ h₁ (fun h => hne h.symm) T hT_comm
    have h0 := congrArg (fun M : Matrix (Fin ρ₁.dim) (Fin ρ₂.dim) ℂ => M i j) hT0
    simp only [T, Matrix.sum_apply, Matrix.zero_apply] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun π _ => ?_
    have hprod : ((ρ₁.mat π * Aᴴ) * Eij * (B * (ρ₂.mat π)ᴴ)) i j =
        (ρ₁.mat π * (Aᴴ * Eij * B) * (ρ₂.mat π)ᴴ) i j := by
      simp only [Matrix.mul_assoc]
    rw [← hprod]
    have hM : ∀ (P : Matrix (Fin ρ₁.dim) (Fin ρ₁.dim) ℂ) (Q : Matrix (Fin ρ₂.dim) (Fin ρ₂.dim) ℂ),
        (P * Eij * Q) i j = P i i * Q j j := fun P Q => by
      simp only [Matrix.mul_apply, Eij, Matrix.of_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        have hz : ∑ a : Fin ρ₁.dim, P i a * (if a = i ∧ b = j then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [hb]
        rw [hz, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (hM (ρ₁.mat π * Aᴴ) (B * (ρ₂.mat π)ᴴ)).symm
  have hsum0 : ∑ π : G, (ρ₁.mat π * Aᴴ).trace * (B * (ρ₂.mat π)ᴴ).trace = 0 := by
    have hexp : ∀ π : G, (ρ₁.mat π * Aᴴ).trace * (B * (ρ₂.mat π)ᴴ).trace =
        ∑ i : Fin ρ₁.dim, ∑ j : Fin ρ₂.dim, (ρ₁.mat π * Aᴴ) i i * (B * (ρ₂.mat π)ᴴ) j j := fun π => by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => hE i j
  have hrew : ∀ π : G,
      ((Real.sqrt (ρ₁.dim : ℝ) : ℝ) : ℂ) * (ρ₁.mat π * Aᴴ).trace *
        (((Real.sqrt (ρ₂.dim : ℝ) : ℝ) : ℂ) * (B * (ρ₂.mat π)ᴴ).trace) =
      (((Real.sqrt (ρ₁.dim : ℝ) : ℝ) : ℂ) * ((Real.sqrt (ρ₂.dim : ℝ) : ℝ) : ℂ)) *
        ((ρ₁.mat π * Aᴴ).trace * (B * (ρ₂.mat π)ᴴ).trace) := fun _ => by ring
  simp_rw [hrew, ← Finset.mul_sum, hsum0, mul_zero]

lemma matEntry_norm_sq_avg [Fintype G] {ρ : URep G} (hirr : IsIrred ρ)
    (A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :
    (1 / (Fintype.card G : ℝ)) * ∑ π : G, ‖matEntry ρ A π‖ ^ 2 = hsNormSq A := by
  have h := schur_orth_same hirr A A
  rw [hsNormSq_eq_trace_conjTranspose_mul] at h
  have hcast : (((1 / (Fintype.card G : ℝ)) * ∑ π : G, ‖matEntry ρ A π‖ ^ 2 : ℝ) : ℂ) =
      ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) * ∑ π : G, star (matEntry ρ A π) * matEntry ρ A π := by
    simp only [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [mul_comm, complex_mul_star_eq_norm_sq]
  exact Complex.ofReal_injective (hcast.trans h)

/-- Restrict a unitary representation to a subgroup. -/
abbrev restrict (ρ : URep G) (J : Subgroup G) : URep J where
  dim := ρ.dim
  dim_pos := ρ.dim_pos
  mat := fun h => ρ.mat h.1
  map_one := ρ.map_one
  map_mul := fun h₁ h₂ => ρ.map_mul h₁.1 h₂.1
  unitary := fun h => ρ.unitary h.1

/-- Pull back a representation along a group homomorphism. -/
abbrev comap {H : Type*} [Group H] (ρ : URep G) (φ : H →* G) : URep H where
  dim := ρ.dim
  dim_pos := ρ.dim_pos
  mat := fun h => ρ.mat (φ h)
  map_one := by rw [MonoidHom.map_one, ρ.map_one]
  map_mul := fun h₁ h₂ => by rw [MonoidHom.map_mul, ρ.map_mul]
  unitary := fun h => ρ.unitary (φ h)

/-- Endomorphism space `End_G(ρ)` as a complex submodule of matrices. -/
def EndRep (ρ : URep G) : Submodule ℂ (Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :=
  { carrier := {T | ∀ g : G, T * ρ.mat g = ρ.mat g * T},
    zero_mem' := fun g => by simp,
    smul_mem' := fun c _ h g => by rw [Matrix.smul_mul, Matrix.mul_smul, h g], add_mem' := fun h1 h2 g => by
      rw [Matrix.add_mul, Matrix.mul_add, h1 g, h2 g] }

/-- Orthogonal decomposition of a unitary rep into a list of irreducible summands. -/
private structure RawDecomp (σ : URep G) where
  len : ℕ
  irrep : Fin len → URep G
  irred : ∀ k : Fin len, IsIrred (irrep k)
  embed : ∀ k : Fin len, Matrix (Fin σ.dim) (Fin (irrep k).dim) ℂ
  intertwine : ∀ (k : Fin len) (g : G), σ.mat g * embed k = embed k * (irrep k).mat g
  orth_self : ∀ k : Fin len, (embed k)ᴴ * embed k = 1
  orth_ne : ∀ (k₁ k₂ : Fin len), k₁ ≠ k₂ → (embed k₁)ᴴ * embed k₂ = 0
  complete : ∑ k : Fin len, embed k * (embed k)ᴴ = 1

/-- Construct a subrepresentation on a nonzero `G`-invariant subspace `W`. -/
private lemma subrep_of_invariant (σ : URep G)
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin σ.dim)))
    (hW_inv : ∀ g : G, ∀ v ∈ W, σ.actLin g v ∈ W)
    (hW_ne : W ≠ ⊥) :
    ∃ (ρ : URep G) (ι : Matrix (Fin σ.dim) (Fin ρ.dim) ℂ),
      ρ.dim = Module.finrank ℂ W ∧
      ιᴴ * ι = 1 ∧
      (∀ v : EuclideanSpace ℂ (Fin σ.dim), v ∈ W → (ι * ιᴴ) *ᵥ v.ofLp = v.ofLp) ∧
      (∀ v : EuclideanSpace ℂ (Fin σ.dim), v ∈ Wᗮ → ιᴴ *ᵥ v.ofLp = 0) ∧
      (∀ g : G, σ.mat g * ι = ι * ρ.mat g) := by
  let k := Module.finrank ℂ W
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : Module.finrank ℂ W = 0 := by omega
    exact hW_ne (Submodule.finrank_eq_zero.mp hk0)
  let bW : OrthonormalBasis (Fin k) ℂ W := stdOrthonormalBasis ℂ W
  let ι : Matrix (Fin σ.dim) (Fin k) ℂ := Matrix.of fun i j => (bW j).1.ofLp i
  have hι_orth : ιᴴ * ι = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ι, Matrix.of_apply]
    have hin : inner ℂ (bW j₁) (bW j₂) = if j₁ = j₂ then (1 : ℂ) else 0 := by
      have ho := (orthonormal_iff_ite.mp bW.orthonormal) j₁ j₂
      exact ho
    change inner ℂ (bW j₁).1 (bW j₂).1 = _ at hin
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hin
    simpa [dotProduct, mul_comm] using hin
  have hι_proj : ∀ v : EuclideanSpace ℂ (Fin σ.dim), v ∈ W → (ι * ιᴴ) *ᵥ v.ofLp = v.ofLp := by
    intro v hv
    have hrep := bW.sum_repr' ⟨v, hv⟩
    ext i
    have hi := congr_arg (fun w : W => w.1.ofLp i) hrep
    simp only [Submodule.coe_sum, SetLike.val_smul, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    rw [← hi]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, ι,
      Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ j : Fin k, ∑ a : Fin σ.dim, (bW j).1.ofLp i * star ((bW j).1.ofLp a) * v.ofLp a
        = ∑ j : Fin k, (∑ a : Fin σ.dim, star ((bW j).1.ofLp a) * v.ofLp a) * (bW j).1.ofLp i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ j : Fin k, inner ℂ (bW j) ⟨v, hv⟩ * (bW j).1.ofLp i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            change _ = inner ℂ (bW j).1 v
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, mul_comm]
  have hι_orth_perp : ∀ v : EuclideanSpace ℂ (Fin σ.dim), v ∈ Wᗮ → ιᴴ *ᵥ v.ofLp = 0 := by
    intro v hv
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply, ι, Matrix.of_apply]
    have h0 : inner ℂ (bW j).1 v = 0 := (Submodule.mem_orthogonal W v).mp hv (bW j).1 (bW j).2
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
    simpa [dotProduct, mul_comm] using h0
  have hcomm_proj : ∀ g : G, σ.mat g * ι = (ι * ιᴴ) * (σ.mat g * ι) := by
    intro g
    ext i j
    have hcol : ∀ M : Matrix (Fin σ.dim) (Fin k) ℂ, M i j = (M *ᵥ Pi.single j 1) i := fun M => by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have h1 : (σ.mat g * ι) *ᵥ Pi.single j 1 = (σ.actLin g (bW j).1).ofLp := by
      ext a
      rw [← Matrix.mulVec_mulVec]
      have hιj : ι *ᵥ Pi.single j (1 : ℂ) = (bW j).1.ofLp := by
        ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply, ι]
      rw [hιj]; rfl
    have h2 : ((ι * ιᴴ) * (σ.mat g * ι)) *ᵥ Pi.single j 1 =
        (ι * ιᴴ) *ᵥ ((σ.mat g * ι) *ᵥ Pi.single j 1) := by rw [Matrix.mulVec_mulVec]
    rw [hcol (σ.mat g * ι), hcol ((ι * ιᴴ) * (σ.mat g * ι)), h2, h1,
      hι_proj _ (hW_inv g (bW j).1 (bW j).2)]
  let ρ : URep G :=
    { dim := k
      dim_pos := hk_pos
      mat := fun g => ιᴴ * σ.mat g * ι
      map_one := by rw [σ.map_one, Matrix.mul_one, hι_orth]
      map_mul := fun g h => by
        calc ιᴴ * σ.mat (g * h) * ι
            = ιᴴ * σ.mat g * (σ.mat h * ι) := by rw [σ.map_mul]; simp only [Matrix.mul_assoc]
          _ = ιᴴ * σ.mat g * ((ι * ιᴴ) * (σ.mat h * ι)) := by rw [← hcomm_proj h]
          _ = (ιᴴ * σ.mat g * ι) * (ιᴴ * σ.mat h * ι) := by simp only [Matrix.mul_assoc]
      unitary := fun g => by
        calc (ιᴴ * σ.mat g * ι)ᴴ * (ιᴴ * σ.mat g * ι)
            = (ιᴴ * (σ.mat g)ᴴ * ι) * (ιᴴ * σ.mat g * ι) := by
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  Matrix.mul_assoc]
          _ = (ιᴴ * σ.mat g⁻¹ * ι) * (ιᴴ * σ.mat g * ι) := by rw [σ.mat_inv]
          _ = ιᴴ * σ.mat g⁻¹ * ((ι * ιᴴ) * (σ.mat g * ι)) := by simp only [Matrix.mul_assoc]
          _ = ιᴴ * σ.mat g⁻¹ * (σ.mat g * ι) := by rw [← hcomm_proj g]
          _ = ιᴴ * (σ.mat g⁻¹ * σ.mat g) * ι := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [← σ.map_mul, inv_mul_cancel, σ.map_one, Matrix.mul_one, hι_orth] }
  refine ⟨ρ, ι, rfl, hι_orth, hι_proj, hι_orth_perp, fun g => ?_⟩
  calc σ.mat g * ι = (ι * ιᴴ) * (σ.mat g * ι) := hcomm_proj g
    _ = ι * (ιᴴ * σ.mat g * ι) := by simp only [Matrix.mul_assoc]

/-- Strong induction on dimension: every `URep G` splits orthogonally into irreps. -/
private lemma exists_rawDecomp : ∀ (n : ℕ) (σ : URep G), σ.dim = n → Nonempty (RawDecomp σ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ hdim
    by_cases hirr : IsIrred σ
    · refine ⟨{
        len := 1
        irrep := fun _ => σ
        irred := fun _ => hirr
        embed := fun _ => 1
        intertwine := fun _ _ => by simp
        orth_self := fun _ => by simp
        orth_ne := fun k₁ k₂ h => absurd (Subsingleton.elim k₁ k₂) h
        complete := by simp }⟩
    · unfold IsIrred at hirr
      push Not at hirr
      obtain ⟨W, hW_inv, hW_ne_bot, hW_ne_top⟩ := hirr
      have hWp_inv : ∀ g : G, ∀ v ∈ Wᗮ, σ.actLin g v ∈ Wᗮ := by
        intro g v hv
        rw [Submodule.mem_orthogonal] at hv ⊢
        intro u hu
        have h1 := σ.actLin_inner g⁻¹ u (σ.actLin g v)
        rw [← σ.actLin_mul, inv_mul_cancel, σ.actLin_one] at h1
        rw [← h1]
        exact hv (σ.actLin g⁻¹ u) (hW_inv g⁻¹ u hu)
      have hWp_ne_bot : Wᗮ ≠ ⊥ := by
        intro hbot
        have htop : W = ⊤ := by
          rw [← Submodule.orthogonal_orthogonal W, hbot, Submodule.bot_orthogonal_eq_top]
        exact hW_ne_top htop
      obtain ⟨ρ₁, ι₁, hdim₁, hι₁_orth, hι₁_proj, hι₁_perp, hι₁_int⟩ :=
        subrep_of_invariant σ W hW_inv hW_ne_bot
      obtain ⟨ρ₂, ι₂, hdim₂, hι₂_orth, hι₂_proj, hι₂_perp, hι₂_int⟩ :=
        subrep_of_invariant σ Wᗮ hWp_inv hWp_ne_bot
      have hsum_dim : ρ₁.dim + ρ₂.dim = σ.dim := by
        rw [hdim₁, hdim₂]
        have h := Submodule.finrank_add_finrank_orthogonal W
        simpa using h
      have hd1_lt : ρ₁.dim < n := by have := ρ₂.dim_pos; omega
      have hd2_lt : ρ₂.dim < n := by have := ρ₁.dim_pos; omega
      obtain ⟨D₁⟩ := ih ρ₁.dim hd1_lt ρ₁ rfl
      obtain ⟨D₂⟩ := ih ρ₂.dim hd2_lt ρ₂ rfl
      have hι12 : ι₁ᴴ * ι₂ = 0 := by
        ext j₁ j₂
        have hcol : (ι₁ᴴ * ι₂) j₁ j₂ = (ι₁ᴴ *ᵥ (ι₂ *ᵥ Pi.single j₂ 1)) j₁ := by
          rw [Matrix.mulVec_mulVec]
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        have hmem : WithLp.toLp 2 (ι₂ *ᵥ Pi.single j₂ (1 : ℂ)) ∈ Wᗮ := by
          rw [Submodule.mem_orthogonal]
          intro w hw
          have hzero : ι₂ᴴ *ᵥ w.ofLp = 0 := by
            have hww : w ∈ (Wᗮ)ᗮ := by rwa [Submodule.orthogonal_orthogonal]
            exact hι₂_perp w hww
          rw [← inner_conj_symm, map_eq_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          change star (ι₂ *ᵥ Pi.single j₂ 1) ⬝ᵥ w.ofLp = 0
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hzero, dotProduct_zero]
        rw [hcol, hι₁_perp _ hmem]; rfl
      have hι21 : ι₂ᴴ * ι₁ = 0 := by
        have := congrArg Matrix.conjTranspose hι12
        simpa [Matrix.conjTranspose_mul] using this
      have hι_sum : ι₁ * ι₁ᴴ + ι₂ * ι₂ᴴ = 1 := by
        have hact : ∀ v : EuclideanSpace ℂ (Fin σ.dim), (ι₁ * ι₁ᴴ + ι₂ * ι₂ᴴ) *ᵥ v.ofLp = v.ofLp := by
          intro v
          have hv : v = W.starProjection v + Wᗮ.starProjection v :=
            (Submodule.starProjection_add_starProjection_orthogonal (K := W) v).symm
          rw [hv, WithLp.ofLp_add, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.add_mulVec]
          have h1 : (ι₁ * ι₁ᴴ) *ᵥ (W.starProjection v).ofLp = (W.starProjection v).ofLp :=
            hι₁_proj _ (Submodule.starProjection_apply_mem W v)
          have h2 : (ι₂ * ι₂ᴴ) *ᵥ (W.starProjection v).ofLp = 0 := by
            rw [← Matrix.mulVec_mulVec,
              hι₂_perp _ (by rw [Submodule.orthogonal_orthogonal]; exact Submodule.starProjection_apply_mem W v),
              Matrix.mulVec_zero]
          have h3 : (ι₁ * ι₁ᴴ) *ᵥ (Wᗮ.starProjection v).ofLp = 0 := by
            rw [← Matrix.mulVec_mulVec, hι₁_perp _ (Submodule.starProjection_apply_mem Wᗮ v),
              Matrix.mulVec_zero]
          have h4 : (ι₂ * ι₂ᴴ) *ᵥ (Wᗮ.starProjection v).ofLp = (Wᗮ.starProjection v).ofLp :=
            hι₂_proj _ (Submodule.starProjection_apply_mem Wᗮ v)
          rw [h1, h2, h3, h4, add_zero, zero_add]
        ext i j
        have h := congr_fun (hact (WithLp.toLp 2 (Pi.single j (1 : ℂ)))) i
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h
      let eSum : Fin (D₁.len + D₂.len) ≃ Fin D₁.len ⊕ Fin D₂.len := finSumFinEquiv.symm
      let irrepSum : Fin D₁.len ⊕ Fin D₂.len → URep G := fun s =>
        match s with
        | Sum.inl a => D₁.irrep a
        | Sum.inr b => D₂.irrep b
      let embSum : ∀ s : Fin D₁.len ⊕ Fin D₂.len,
          Matrix (Fin σ.dim) (Fin (irrepSum s).dim) ℂ := fun s =>
        match s with
        | Sum.inl a => ι₁ * D₁.embed a
        | Sum.inr b => ι₂ * D₂.embed b
      refine ⟨{
        len := D₁.len + D₂.len
        irrep := fun k => irrepSum (eSum k)
        irred := fun k => by
          generalize eSum k = s
          cases s with
          | inl a => exact D₁.irred a
          | inr b => exact D₂.irred b
        embed := fun k => embSum (eSum k)
        intertwine := fun k g => by
          generalize eSum k = s
          cases s with
          | inl a =>
            dsimp only [irrepSum, embSum]
            rw [← Matrix.mul_assoc, hι₁_int g, Matrix.mul_assoc, D₁.intertwine a g, ← Matrix.mul_assoc]
          | inr b =>
            dsimp only [irrepSum, embSum]
            rw [← Matrix.mul_assoc, hι₂_int g, Matrix.mul_assoc, D₂.intertwine b g, ← Matrix.mul_assoc]
        orth_self := fun k => by
          generalize eSum k = s
          cases s with
          | inl a =>
            dsimp only [irrepSum, embSum]
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ι₁ᴴ ι₁, hι₁_orth, Matrix.one_mul, D₁.orth_self a]
          | inr b =>
            dsimp only [irrepSum, embSum]
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc ι₂ᴴ ι₂, hι₂_orth, Matrix.one_mul, D₂.orth_self b]
        orth_ne := fun k₁ k₂ hne => by
          have hsne : eSum k₁ ≠ eSum k₂ := fun h => hne (eSum.injective h)
          generalize eSum k₁ = s₁ at hsne ⊢
          generalize eSum k₂ = s₂ at hsne ⊢
          cases s₁ with
          | inl a₁ =>
            cases s₂ with
            | inl a₂ =>
              have ha : a₁ ≠ a₂ := fun h => hsne (congrArg Sum.inl h)
              dsimp only [irrepSum, embSum]
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc ι₁ᴴ ι₁, hι₁_orth, Matrix.one_mul, D₁.orth_ne a₁ a₂ ha]
            | inr b₂ =>
              dsimp only [irrepSum, embSum]
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc ι₁ᴴ ι₂, hι12, Matrix.zero_mul, Matrix.mul_zero]
          | inr b₁ =>
            cases s₂ with
            | inl a₂ =>
              dsimp only [irrepSum, embSum]
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc ι₂ᴴ ι₁, hι21, Matrix.zero_mul, Matrix.mul_zero]
            | inr b₂ =>
              have hb : b₁ ≠ b₂ := fun h => hsne (congrArg Sum.inr h)
              dsimp only [irrepSum, embSum]
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
              rw [← Matrix.mul_assoc ι₂ᴴ ι₂, hι₂_orth, Matrix.one_mul, D₂.orth_ne b₁ b₂ hb]
        complete := by
          rw [Fintype.sum_equiv eSum _ (fun s : Fin D₁.len ⊕ Fin D₂.len =>
            embSum s * (embSum s)ᴴ) (fun _ => rfl)]
          rw [Fintype.sum_sum_type]
          dsimp only [embSum]
          have h1 : ∑ a : Fin D₁.len, (ι₁ * D₁.embed a) * (ι₁ * D₁.embed a)ᴴ = ι₁ * ι₁ᴴ := by
            have hrew : ∀ a, (ι₁ * D₁.embed a) * (ι₁ * D₁.embed a)ᴴ =
                ι₁ * (D₁.embed a * (D₁.embed a)ᴴ) * ι₁ᴴ := fun a => by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            simp_rw [hrew]
            rw [← Matrix.sum_mul, ← Matrix.mul_sum, D₁.complete, Matrix.mul_one]
          have h2 : ∑ b : Fin D₂.len, (ι₂ * D₂.embed b) * (ι₂ * D₂.embed b)ᴴ = ι₂ * ι₂ᴴ := by
            have hrew : ∀ b, (ι₂ * D₂.embed b) * (ι₂ * D₂.embed b)ᴴ =
                ι₂ * (D₂.embed b * (D₂.embed b)ᴴ) * ι₂ᴴ := fun b => by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            simp_rw [hrew]
            rw [← Matrix.sum_mul, ← Matrix.mul_sum, D₂.complete, Matrix.mul_one]
          rw [h1, h2, hι_sum] }⟩

/-- Isotypic orthogonal decomposition of any finite-dimensional unitary rep `σ`. -/
structure IsoDecomp (σ : URep G) where
  len : ℕ
  irrep : Fin len → URep G
  irred : ∀ k : Fin len, IsIrred (irrep k)
  distinct : ∀ k₁ k₂ : Fin len, k₁ ≠ k₂ → ¬ EquivRep (irrep k₁) (irrep k₂)
  mult : Fin len → ℕ
  mult_pos : ∀ k : Fin len, 0 < mult k
  embed : ∀ k : Fin len, Fin (mult k) → Matrix (Fin σ.dim) (Fin (irrep k).dim) ℂ
  intertwine : ∀ (k : Fin len) (a : Fin (mult k)) (g : G),
    σ.mat g * embed k a = embed k a * (irrep k).mat g
  orth_same : ∀ (k : Fin len) (a b : Fin (mult k)),
    (embed k a)ᴴ * embed k b = if a = b then 1 else 0
  orth_ne : ∀ (k₁ k₂ : Fin len), k₁ ≠ k₂ → ∀ (a : Fin (mult k₁)) (b : Fin (mult k₂)),
    (embed k₁ a)ᴴ * embed k₂ b = 0
  complete : ∑ k : Fin len, ∑ a : Fin (mult k), embed k a * (embed k a)ᴴ = 1

/-- Isotypic projection `P_k = ∑_a ι_{k,a} ι_{k,a}ᴴ`. -/
def IsoDecomp.proj {σ : URep G} (D : IsoDecomp σ) (k : Fin D.len) :
    Matrix (Fin σ.dim) (Fin σ.dim) ℂ :=
  ∑ a : Fin (D.mult k), D.embed k a * (D.embed k a)ᴴ

lemma IsoDecomp.proj_conjTranspose {σ : URep G} (D : IsoDecomp σ) (k : Fin D.len) :
    (D.proj k)ᴴ = D.proj k := by
  unfold IsoDecomp.proj
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => by
    simp [Matrix.conjTranspose_mul]

lemma IsoDecomp.proj_mul_self {σ : URep G} (D : IsoDecomp σ) (k : Fin D.len) :
    D.proj k * D.proj k = D.proj k := by
  unfold IsoDecomp.proj
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single a]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (D.embed k a)ᴴ (D.embed k a), D.orth_same k a a]
    simp
  · intro b _ hba
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (D.embed k a)ᴴ (D.embed k b), D.orth_same k a b]
    simp [Ne.symm hba]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma IsoDecomp.proj_trace {σ : URep G} (D : IsoDecomp σ) (k : Fin D.len) :
    (D.proj k).trace = ((D.mult k : ℂ) * ((D.irrep k).dim : ℂ)) := by
  unfold IsoDecomp.proj
  rw [Matrix.trace_sum]
  have h1 : ∀ a : Fin (D.mult k), (D.embed k a * (D.embed k a)ᴴ).trace = ((D.irrep k).dim : ℂ) := fun a => by
    rw [Matrix.trace_mul_comm, D.orth_same k a a]; simp
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma IsoDecomp.sum_proj {σ : URep G} (D : IsoDecomp σ) :
    ∑ k : Fin D.len, D.proj k = 1 :=
  D.complete

/-- Deduplicate a list of representations up to `EquivRep`. -/
private def dedupReps : List (URep G) → List (URep G)
  | [] => []
  | ρ :: tl =>
    let rest := dedupReps tl
    if ∃ η ∈ rest, EquivRep ρ η then rest else ρ :: rest

private lemma dedupReps_mem_subset (L : List (URep G)) :
    ∀ ρ ∈ dedupReps L, ρ ∈ L := by
  induction L with
  | nil => simp [dedupReps]
  | cons a tl ih =>
    intro ρ hρ
    simp only [dedupReps] at hρ
    split_ifs at hρ
    · exact List.mem_cons_of_mem a (ih ρ hρ)
    · rcases List.mem_cons.mp hρ with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih ρ h)

private lemma dedupReps_covers (L : List (URep G)) :
    ∀ ρ ∈ L, ∃ η ∈ dedupReps L, EquivRep ρ η := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    intro ρ hρ
    simp only [dedupReps]
    rcases List.mem_cons.mp hρ with rfl | h
    · split_ifs with hex
      · exact hex
      · exact ⟨ρ, List.mem_cons_self, EquivRep.refl ρ⟩
    · split_ifs
      · exact ih ρ h
      · obtain ⟨η, hη, heq⟩ := ih ρ h
        exact ⟨η, List.mem_cons_of_mem a hη, heq⟩

private lemma dedupReps_pairwise (L : List (URep G)) :
    (dedupReps L).Pairwise (fun ρ₁ ρ₂ => ¬ EquivRep ρ₁ ρ₂) := by
  induction L with
  | nil => simp [dedupReps]
  | cons a tl ih =>
    simp only [dedupReps]
    split_ifs with hex
    · exact ih
    · push Not at hex
      exact List.pairwise_cons.mpr ⟨hex, ih⟩

/-- Every `URep G` admits an isotypic orthogonal decomposition. -/
theorem exists_isoDecomp (σ : URep G) : Nonempty (IsoDecomp σ) := by
  obtain ⟨R⟩ := exists_rawDecomp σ.dim σ rfl
  let rawList : List (URep G) := List.ofFn R.irrep
  let reps : List (URep G) := dedupReps rawList
  have hreps_irred : ∀ k : Fin reps.length, IsIrred reps[k] := by
    intro k
    have hmem : reps[k] ∈ rawList := dedupReps_mem_subset rawList _ (List.getElem_mem k.isLt)
    rw [List.mem_ofFn] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [← hj]; exact R.irred j
  have hreps_dist : ∀ k₁ k₂ : Fin reps.length, k₁ ≠ k₂ → ¬ EquivRep reps[k₁] reps[k₂] := by
    intro k₁ k₂ hne
    have hpw := dedupReps_pairwise rawList
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw k₁.1 k₂.1 k₁.2 k₂.2 hlt
    · intro h; exact List.pairwise_iff_getElem.mp hpw k₂.1 k₁.1 k₂.2 k₁.2 hgt h.symm
  have hassign_ex : ∀ j : Fin R.len, ∃ k : Fin reps.length, EquivRep (R.irrep j) reps[k] := by
    intro j
    have hmem : R.irrep j ∈ rawList := List.mem_ofFn.mpr ⟨j, rfl⟩
    obtain ⟨η, hη, heq⟩ := dedupReps_covers rawList _ hmem
    obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hη
    exact ⟨⟨idx, hlt⟩, heq⟩
  let assign : Fin R.len → Fin reps.length := fun j => Classical.choose (hassign_ex j)
  have hassign_eq : ∀ j : Fin R.len, EquivRep (R.irrep j) reps[assign j] :=
    fun j => Classical.choose_spec (hassign_ex j)
  let bucket : Fin reps.length → Finset (Fin R.len) :=
    fun k => Finset.univ.filter fun j => assign j = k
  have hbucket_ne : ∀ k : Fin reps.length, (bucket k).Nonempty := by
    intro k
    have hmem : reps[k] ∈ rawList := dedupReps_mem_subset rawList _ (List.getElem_mem k.isLt)
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hmem
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    by_contra hne
    have he1 : EquivRep (R.irrep j) reps[assign j] := hassign_eq j
    have he2 : EquivRep reps[k] reps[assign j] := by
      have htmp : EquivRep reps[k] (R.irrep j) := by rw [hj]; exact EquivRep.refl _
      exact htmp.trans he1
    exact hreps_dist k (assign j) (Ne.symm hne) he2
  let eBuck : ∀ k : Fin reps.length, Fin (bucket k).card ≃ {j : Fin R.len // j ∈ bucket k} :=
    fun k => (Fintype.equivFinOfCardEq (Fintype.card_coe (bucket k))).symm
  have hU_ex : ∀ (k : Fin reps.length) (a : Fin (bucket k).card),
      EquivRep (R.irrep (eBuck k a).1) reps[k] := fun k a => by
    have hj : assign (eBuck k a).1 = k := (Finset.mem_filter.mp (eBuck k a).2).2
    simpa [hj] using hassign_eq (eBuck k a).1
  let U_ka : ∀ (k : Fin reps.length) (a : Fin (bucket k).card),
      Matrix (Fin reps[k].dim) (Fin (R.irrep (eBuck k a).1).dim) ℂ :=
    fun k a => Classical.choose (hU_ex k a)
  have hU_spec : ∀ (k : Fin reps.length) (a : Fin (bucket k).card),
      (U_ka k a)ᴴ * U_ka k a = 1 ∧ U_ka k a * (U_ka k a)ᴴ = 1 ∧
      ∀ g : G, U_ka k a * (R.irrep (eBuck k a).1).mat g = reps[k].mat g * U_ka k a :=
    fun k a => Classical.choose_spec (hU_ex k a)
  let embOf : ∀ (k : Fin reps.length) (a : Fin (bucket k).card),
      Matrix (Fin σ.dim) (Fin reps[k].dim) ℂ :=
    fun k a => R.embed (eBuck k a).1 * (U_ka k a)ᴴ
  refine ⟨{
    len := reps.length
    irrep := fun k => reps[k]
    irred := hreps_irred
    distinct := hreps_dist
    mult := fun k => (bucket k).card
    mult_pos := fun k => Finset.card_pos.mpr (hbucket_ne k)
    embed := embOf
    intertwine := fun k a g => by
      dsimp only [embOf]
      have hU := hU_spec k a
      have hUinv : (R.irrep (eBuck k a).1).mat g * (U_ka k a)ᴴ = (U_ka k a)ᴴ * reps[k].mat g := by
        have h1 := congrArg (fun M => (U_ka k a)ᴴ * M * (U_ka k a)ᴴ) (hU.2.2 g)
        rw [← Matrix.mul_assoc (U_ka k a)ᴴ (U_ka k a), hU.1, Matrix.one_mul,
          Matrix.mul_assoc (U_ka k a)ᴴ, Matrix.mul_assoc (reps[k].mat g), hU.2.1, Matrix.mul_one] at h1
        exact h1
      rw [← Matrix.mul_assoc, R.intertwine (eBuck k a).1 g, Matrix.mul_assoc, hUinv, ← Matrix.mul_assoc]
    orth_same := fun k a b => by
      dsimp only [embOf]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (R.embed (eBuck k a).1)ᴴ (R.embed (eBuck k a).1),
          R.orth_self (eBuck k a).1, Matrix.one_mul, (hU_spec k a).2.1]
      · simp only [hab, ite_false]
        have hjne : (eBuck k a).1 ≠ (eBuck k b).1 := fun h => hab ((eBuck k).injective (Subtype.ext h))
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R.embed (eBuck k a).1)ᴴ,
          R.orth_ne _ _ hjne, Matrix.zero_mul, Matrix.mul_zero]
    orth_ne := fun k₁ k₂ hne a b => by
      dsimp only [embOf]
      have hj₁ : assign (eBuck k₁ a).1 = k₁ := (Finset.mem_filter.mp (eBuck k₁ a).2).2
      have hj₂ : assign (eBuck k₂ b).1 = k₂ := (Finset.mem_filter.mp (eBuck k₂ b).2).2
      have hjne : (eBuck k₁ a).1 ≠ (eBuck k₂ b).1 := fun h => hne (by rw [← hj₁, ← hj₂, h])
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (R.embed (eBuck k₁ a).1)ᴴ,
        R.orth_ne _ _ hjne, Matrix.zero_mul, Matrix.mul_zero]
    complete := by
      have hterm : ∀ (k : Fin reps.length) (a : Fin (bucket k).card),
          embOf k a * (embOf k a)ᴴ = R.embed (eBuck k a).1 * (R.embed (eBuck k a).1)ᴴ := by
        intro k a
        dsimp only [embOf]
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U_ka k a)ᴴ (U_ka k a), (hU_spec k a).1, Matrix.one_mul]
      simp_rw [hterm]
      have hinner : ∀ k : Fin reps.length,
          ∑ a : Fin (bucket k).card, R.embed (eBuck k a).1 * (R.embed (eBuck k a).1)ᴴ =
          ∑ j ∈ bucket k, R.embed j * (R.embed j)ᴴ := fun k => by
        rw [Fintype.sum_equiv (eBuck k) _ (fun p : {j : Fin R.len // j ∈ bucket k} =>
          R.embed p.1 * (R.embed p.1)ᴴ) (fun _ => rfl)]
        exact Finset.sum_attach (bucket k) (fun j => R.embed j * (R.embed j)ᴴ)
      simp_rw [hinner]
      rw [Finset.sum_fiberwise_of_maps_to (g := assign) (fun _ _ => Finset.mem_univ _)]
      exact R.complete }⟩

/-- Dimension of `End_G(σ)` equals `∑ k, mult(k)^2`. -/
theorem IsoDecomp.finrank_end_eq {σ : URep G} (D : IsoDecomp σ) :
    Module.finrank ℂ (EndRep σ) = ∑ k : Fin D.len, (D.mult k) ^ 2 := by
  let Idx := Σ k : Fin D.len, Fin (D.mult k) × Fin (D.mult k)
  let Emat : Idx → Matrix (Fin σ.dim) (Fin σ.dim) ℂ :=
    fun p => D.embed p.1 p.2.1 * (D.embed p.1 p.2.2)ᴴ
  have hEmem : ∀ p : Idx, Emat p ∈ EndRep σ := by
    intro ⟨k, a, b⟩ g
    dsimp only [Emat]
    have hstar : (D.embed k b)ᴴ * σ.mat g = (D.irrep k).mat g * (D.embed k b)ᴴ := by
      have h1 := congrArg Matrix.conjTranspose (D.intertwine k b g⁻¹)
      simp only [Matrix.conjTranspose_mul, σ.mat_inv, (D.irrep k).mat_inv,
        Matrix.conjTranspose_conjTranspose] at h1
      exact h1
    rw [Matrix.mul_assoc, hstar, ← Matrix.mul_assoc, ← D.intertwine k a g, Matrix.mul_assoc]
  let bVec : Idx → EndRep σ := fun p => ⟨Emat p, hEmem p⟩
  have hli : LinearIndependent ℂ bVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    rcases p with ⟨k, a, b⟩
    have hmat : ∑ q : Idx, c q • Emat q = 0 := by
      have h1 := congrArg Subtype.val hc
      simpa [bVec, Submodule.coe_sum] using h1
    have hmul : ∑ q : Idx, (D.embed k a)ᴴ * (c q • Emat q) * D.embed k b = 0 := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hmat, Matrix.mul_zero, Matrix.zero_mul]
    have hterm_eq : (D.embed k a)ᴴ * (c ⟨k, a, b⟩ • Emat ⟨k, a, b⟩) * D.embed k b =
        c ⟨k, a, b⟩ • (1 : Matrix (Fin (D.irrep k).dim) (Fin (D.irrep k).dim) ℂ) := by
      dsimp only [Emat]
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [← Matrix.mul_assoc (D.embed k a)ᴴ, Matrix.mul_assoc ((D.embed k a)ᴴ * D.embed k a),
        D.orth_same k a a, D.orth_same k b b]
      simp
    have hterm_ne : ∀ q : Idx, q ≠ ⟨k, a, b⟩ →
        (D.embed k a)ᴴ * (c q • Emat q) * D.embed k b = 0 := by
      rintro ⟨k', a', b'⟩ hne
      dsimp only [Emat]
      rw [Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_assoc (D.embed k a)ᴴ, Matrix.mul_assoc ((D.embed k a)ᴴ * D.embed k' a')]
      by_cases hk : k = k'
      · subst hk
        by_cases ha : a = a'
        · subst ha
          have hb : b' ≠ b := fun h => hne (by subst h; rfl)
          rw [D.orth_same k a a, D.orth_same k b' b]; simp [hb]
        · rw [D.orth_same k a a']; simp [ha]
      · rw [D.orth_ne k k' hk a a', Matrix.zero_mul, smul_zero]
    rw [Finset.sum_eq_single ⟨k, a, b⟩ (fun q _ hq => hterm_ne q hq)
      (fun h => absurd (Finset.mem_univ _) h), hterm_eq] at hmul
    have h0 := congrArg (fun M : Matrix (Fin (D.irrep k).dim) (Fin (D.irrep k).dim) ℂ =>
      M ⟨0, (D.irrep k).dim_pos⟩ ⟨0, (D.irrep k).dim_pos⟩) hmul
    simpa using h0
  have hspan : Submodule.span ℂ (Set.range bVec) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro ⟨T, hT⟩
    have hblock_ne : ∀ (k₁ k₂ : Fin D.len), k₁ ≠ k₂ → ∀ a b,
        (D.embed k₁ a)ᴴ * T * D.embed k₂ b = 0 := by
      intro k₁ k₂ hne a b
      refine schur_hom_zero (D.irred k₂) (D.irred k₁) (fun h => D.distinct k₁ k₂ hne h.symm) _ ?_
      intro g
      have hstar : (D.embed k₁ a)ᴴ * σ.mat g = (D.irrep k₁).mat g * (D.embed k₁ a)ᴴ := by
        have h1 := congrArg Matrix.conjTranspose (D.intertwine k₁ a g⁻¹)
        simp only [Matrix.conjTranspose_mul, σ.mat_inv, (D.irrep k₁).mat_inv,
          Matrix.conjTranspose_conjTranspose] at h1
        exact h1
      calc (D.embed k₁ a)ᴴ * T * D.embed k₂ b * (D.irrep k₂).mat g
          = (D.embed k₁ a)ᴴ * (T * (σ.mat g * D.embed k₂ b)) := by
              rw [Matrix.mul_assoc, ← D.intertwine k₂ b g, Matrix.mul_assoc]
        _ = ((D.embed k₁ a)ᴴ * σ.mat g) * (T * D.embed k₂ b) := by
              rw [← Matrix.mul_assoc T, hT g, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (D.irrep k₁).mat g * ((D.embed k₁ a)ᴴ * T * D.embed k₂ b) := by
              rw [hstar]; simp only [Matrix.mul_assoc]
    have hblock_same : ∀ (k : Fin D.len) (a b : Fin (D.mult k)),
        ∃ c : ℂ, (D.embed k a)ᴴ * T * D.embed k b = c • 1 := by
      intro k a b
      refine schur_end (D.irred k) _ ?_
      intro g
      have hstar : (D.embed k a)ᴴ * σ.mat g = (D.irrep k).mat g * (D.embed k a)ᴴ := by
        have h1 := congrArg Matrix.conjTranspose (D.intertwine k a g⁻¹)
        simp only [Matrix.conjTranspose_mul, σ.mat_inv, (D.irrep k).mat_inv,
          Matrix.conjTranspose_conjTranspose] at h1
        exact h1
      calc (D.embed k a)ᴴ * T * D.embed k b * (D.irrep k).mat g
          = (D.embed k a)ᴴ * (T * (σ.mat g * D.embed k b)) := by
              rw [Matrix.mul_assoc, ← D.intertwine k b g, Matrix.mul_assoc]
        _ = ((D.embed k a)ᴴ * σ.mat g) * (T * D.embed k b) := by
              rw [← Matrix.mul_assoc T, hT g, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (D.irrep k).mat g * ((D.embed k a)ᴴ * T * D.embed k b) := by
              rw [hstar]; simp only [Matrix.mul_assoc]
    let coeff : Idx → ℂ := fun p => Classical.choose (hblock_same p.1 p.2.1 p.2.2)
    have hcoeff : ∀ (k : Fin D.len) (a b : Fin (D.mult k)),
        (D.embed k a)ᴴ * T * D.embed k b = coeff ⟨k, a, b⟩ • 1 :=
      fun k a b => Classical.choose_spec (hblock_same k a b)
    have hTeq : T = ∑ p : Idx, coeff p • Emat p := by
      calc T = 1 * T * 1 := by simp
        _ = (∑ k₁ : Fin D.len, ∑ a : Fin (D.mult k₁), D.embed k₁ a * (D.embed k₁ a)ᴴ) * T *
            (∑ k₂ : Fin D.len, ∑ b : Fin (D.mult k₂), D.embed k₂ b * (D.embed k₂ b)ᴴ) := by
              rw [D.complete]
        _ = ∑ k₁ : Fin D.len, ∑ k₂ : Fin D.len, ∑ a : Fin (D.mult k₁), ∑ b : Fin (D.mult k₂),
              D.embed k₁ a * ((D.embed k₁ a)ᴴ * T * D.embed k₂ b) * (D.embed k₂ b)ᴴ := by
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k₂ _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp only [Matrix.mul_assoc]
        _ = ∑ k : Fin D.len, ∑ a : Fin (D.mult k), ∑ b : Fin (D.mult k),
              coeff ⟨k, a, b⟩ • Emat ⟨k, a, b⟩ := by
              refine Finset.sum_congr rfl fun k₁ _ => ?_
              rw [Finset.sum_eq_single k₁]
              · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                rw [hcoeff k₁ a b, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
              · intro k₂ _ hne
                refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
                rw [hblock_ne k₁ k₂ (Ne.symm hne) a b, Matrix.mul_zero, Matrix.zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ p : Idx, coeff p • Emat p := by
              rw [Fintype.sum_sigma]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Fintype.sum_prod_type]
    have hmem_sum : (∑ p : Idx, coeff p • bVec p) ∈ Submodule.span ℂ (Set.range bVec) :=
      Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
    have heq_sub : (⟨T, hT⟩ : EndRep σ) = ∑ p : Idx, coeff p • bVec p := by
      apply Subtype.ext
      simpa [bVec, Submodule.coe_sum] using hTeq
    rw [heq_sub]; exact hmem_sum
  let basis := Module.Basis.mk hli (le_of_eq hspan.symm)
  rw [Module.finrank_eq_card_basis basis, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun k _ => by
    rw [Fintype.card_prod, Fintype.card_fin, sq]

/-- Left regular representation of a finite group `G`. -/
def regRep (G : Type*) [Group G] [Fintype G] [DecidableEq G] : URep G :=
  let e : Fin (Fintype.card G) ≃ G := (Fintype.equivFin G).symm
  { dim := Fintype.card G
    dim_pos := Fintype.card_pos
    mat := fun g => Matrix.of fun i j => if e i = g * e j then (1 : ℂ) else 0
    map_one := by
      ext i j
      simp only [Matrix.of_apply, one_mul, Matrix.one_apply, e.injective.eq_iff]
    map_mul := fun g h => by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (e.symm (h * e j))]
      · simp [e.apply_symm_apply, mul_assoc]
      · intro k _ hk
        have hne : e k ≠ h * e j := fun h' => hk (e.injective (by rw [h', e.apply_symm_apply]))
        simp [hne]
      · intro hk; exact absurd (Finset.mem_univ _) hk
    unitary := fun g => by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (e.symm (g * e i))]
      · simp only [e.apply_symm_apply, ite_true, star_one, one_mul]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : g * e i ≠ g * e j := fun h => hij (e.injective (mul_left_cancel h))
          simp [hij, hne]
      · intro k _ hk
        have hne : e k ≠ g * e i := fun h' => hk (e.injective (by rw [h', e.apply_symm_apply]))
        simp [hne]
      · intro hk; exact absurd (Finset.mem_univ _) hk }

/-- Canonical index equivalence between `Fin (regRep G).dim` and `G`. -/
def regEquiv (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Fin (regRep G).dim ≃ G :=
  (Fintype.equivFin G).symm

lemma regRep_mat_apply [Fintype G] [DecidableEq G] (g : G) (i j : Fin (regRep G).dim) :
    (regRep G).mat g i j = if regEquiv G i = g * regEquiv G j then (1 : ℂ) else 0 := rfl

/-- Canonical isotypic decomposition of the regular representation. -/
def regIsoDecomp (G : Type*) [Group G] [Fintype G] [DecidableEq G] : IsoDecomp (regRep G) :=
  Classical.choice (exists_isoDecomp (regRep G))

/-- Number of isomorphism classes of irreps of a finite group `G`. -/
def irrCount (G : Type*) [Group G] [Fintype G] [DecidableEq G] : ℕ :=
  (regIsoDecomp G).len

/-- Complete family of pairwise non-isomorphic irreps of `G`. -/
def irrRep (G : Type*) [Group G] [Fintype G] [DecidableEq G] (k : Fin (irrCount G)) : URep G :=
  (regIsoDecomp G).irrep k

lemma irrRep_isIrred (G : Type*) [Group G] [Fintype G] [DecidableEq G] (k : Fin (irrCount G)) :
    IsIrred (irrRep G k) :=
  (regIsoDecomp G).irred k

lemma irrRep_distinct (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    {k₁ k₂ : Fin (irrCount G)} (hne : k₁ ≠ k₂) :
    ¬ EquivRep (irrRep G k₁) (irrRep G k₂) :=
  (regIsoDecomp G).distinct k₁ k₂ hne

/-- Every irreducible representation of `G` is equivalent to some `irrRep G k`. -/
theorem exists_equiv_irrRep [Fintype G] [DecidableEq G] {σ : URep G} (hirr : IsIrred σ) :
    ∃ k : Fin (irrCount G), EquivRep σ (irrRep G k) := by
  by_contra hnone
  push Not at hnone
  let e : Fin (regRep G).dim ≃ G := regEquiv G
  let i0 : Fin σ.dim := ⟨0, σ.dim_pos⟩
  let T : Matrix (Fin (regRep G).dim) (Fin σ.dim) ℂ :=
    Matrix.of fun r c => (σ.mat (e r)⁻¹) i0 c
  have hT_comm : ∀ g : G, T * σ.mat g = (regRep G).mat g * T := by
    intro g
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hlhs : ∑ a : Fin σ.dim, T r a * (σ.mat g) a c = (σ.mat ((e r)⁻¹ * g)) i0 c := by
      rw [σ.map_mul, Matrix.mul_apply]; rfl
    rw [hlhs]
    rw [Finset.sum_eq_single (e.symm (g⁻¹ * e r))]
    · rw [regRep_mat_apply]
      have h1 : regEquiv G r = g * regEquiv G (e.symm (g⁻¹ * e r)) := by
        change e r = g * e (e.symm (g⁻¹ * e r))
        rw [e.apply_symm_apply, mul_inv_cancel_left]
      have h2 : (e (e.symm (g⁻¹ * e r)))⁻¹ = (e r)⁻¹ * g := by
        rw [e.apply_symm_apply]; group
      rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), one_mul]
      change σ.mat ((e r)⁻¹ * g) i0 c = σ.mat (e (e.symm (g⁻¹ * e r)))⁻¹ i0 c
      rw [h2]
    · intro k _ hk
      rw [regRep_mat_apply]
      have hne : regEquiv G r ≠ g * regEquiv G k := fun h =>
        hk (e.injective (by simp only [e]; rw [Equiv.apply_symm_apply, h, inv_mul_cancel_left]))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let D := regIsoDecomp G
  have hcomp_zero : ∀ (k : Fin D.len) (a : Fin (D.mult k)), (D.embed k a)ᴴ * T = 0 := by
    intro k a
    refine schur_hom_zero hirr (D.irred k) (hnone k) ((D.embed k a)ᴴ * T) ?_
    intro g
    have hstar : (D.embed k a)ᴴ * (regRep G).mat g = (D.irrep k).mat g * (D.embed k a)ᴴ := by
      have h1 := congrArg Matrix.conjTranspose (D.intertwine k a g⁻¹)
      simp only [Matrix.conjTranspose_mul, (regRep G).mat_inv, (D.irrep k).mat_inv,
        Matrix.conjTranspose_conjTranspose] at h1
      exact h1
    rw [Matrix.mul_assoc, hT_comm g, ← Matrix.mul_assoc, hstar, Matrix.mul_assoc]
  have hT0 : T = 0 := by
    calc T = 1 * T := (Matrix.one_mul T).symm
      _ = (∑ k : Fin D.len, ∑ a : Fin (D.mult k), D.embed k a * (D.embed k a)ᴴ) * T := by
            rw [D.complete]
      _ = ∑ k : Fin D.len, ∑ a : Fin (D.mult k), D.embed k a * ((D.embed k a)ᴴ * T) := by
            simp only [Matrix.sum_mul, Matrix.mul_assoc]
      _ = 0 := Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => by
            rw [hcomp_zero k a, Matrix.mul_zero]
  have h1 := congrArg (fun M : Matrix (Fin (regRep G).dim) (Fin σ.dim) ℂ => M (e.symm 1) i0) hT0
  have h2 : T (e.symm 1) i0 = 1 := by
    change σ.mat (e (e.symm 1))⁻¹ i0 i0 = 1
    rw [e.apply_symm_apply, inv_one, σ.map_one, Matrix.one_apply_eq]
  rw [h2, Matrix.zero_apply] at h1
  exact one_ne_zero h1

/-- Fourier coefficient of `f : G → ℂ` at irrep `ρ`. -/
def fourierCoeff [Fintype G] (ρ : URep G) (f : G → ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ :=
  ((Real.sqrt (ρ.dim : ℝ) / (Fintype.card G : ℝ) : ℝ) : ℂ) • ∑ π : G, f π • ρ.mat π

lemma fourierCoeff_eq_inner [Fintype G] (ρ : URep G) (f : G → ℂ)
    (A : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :
    ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) * ∑ π : G, star (matEntry ρ A π) * f π =
      (Aᴴ * fourierCoeff ρ f).trace := by
  unfold matEntry fourierCoeff
  have hstar : ∀ π : G, star (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) * (A * (ρ.mat π)ᴴ).trace) =
      ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) * (ρ.mat π * Aᴴ).trace := fun π => by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
      ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp_rw [hstar]
  rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  simp_rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Matrix.trace_mul_comm Aᴴ (ρ.mat π)]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  ring

/-- Peter-Weyl completeness: every `f : G → ℂ` equals the sum of its irrep Fourier projections. -/
theorem peter_weyl_decomp [Fintype G] [DecidableEq G] (f : G → ℂ) (π : G) :
    f π = ∑ k : Fin (irrCount G), matEntry (irrRep G k) (fourierCoeff (irrRep G k) f) π := by
  let g : G → ℂ := fun τ =>
    f τ - ∑ k : Fin (irrCount G), matEntry (irrRep G k) (fourierCoeff (irrRep G k) f) τ
  suffices hg : g = 0 by
    have h0 := congr_fun hg π
    exact sub_eq_zero.mp h0
  have horth : ∀ (k : Fin (irrCount G)) (A : Matrix (Fin (irrRep G k).dim) (Fin (irrRep G k).dim) ℂ),
      ∑ τ : G, star (matEntry (irrRep G k) A τ) * g τ = 0 := by
    intro k A
    have hG : ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have hp : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero hp.ne')
    refine mul_left_cancel₀ hG ?_
    rw [mul_zero]
    have hsub : ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
        ∑ τ : G, star (matEntry (irrRep G k) A τ) * g τ =
        ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) * ∑ τ : G, star (matEntry (irrRep G k) A τ) * f τ -
        ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) * ∑ τ : G, ∑ j : Fin (irrCount G),
          star (matEntry (irrRep G k) A τ) *
            matEntry (irrRep G j) (fourierCoeff (irrRep G j) f) τ := by
      simp only [g, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsub]
    have h1 : ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
        ∑ τ : G, star (matEntry (irrRep G k) A τ) * f τ =
        (Aᴴ * fourierCoeff (irrRep G k) f).trace :=
      fourierCoeff_eq_inner (irrRep G k) f A
    have h2 : ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) *
        ∑ τ : G, ∑ j : Fin (irrCount G),
          star (matEntry (irrRep G k) A τ) *
            matEntry (irrRep G j) (fourierCoeff (irrRep G j) f) τ =
        (Aᴴ * fourierCoeff (irrRep G k) f).trace := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_eq_single k]
      · exact schur_orth_same (irrRep_isIrred G k) A (fourierCoeff (irrRep G k) f)
      · intro j _ hjk
        exact schur_orth_ne (irrRep_isIrred G k) (irrRep_isIrred G j)
          (irrRep_distinct G (Ne.symm hjk)) A _
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, sub_self]
  let e : Fin (regRep G).dim ≃ G := regEquiv G
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin (regRep G).dim)) :=
    { carrier := {v | ∀ (k : Fin (irrCount G)) (A : Matrix (Fin (irrRep G k).dim) (Fin (irrRep G k).dim) ℂ),
        ∑ τ : G, star (matEntry (irrRep G k) A τ) * v.ofLp (e.symm τ) = 0},
      zero_mem' := fun k A => by
        refine Finset.sum_eq_zero fun τ _ => by change _ * (0 : ℂ) = 0; ring,
      smul_mem' := fun c v hv k A => by
        have hrew : ∀ τ : G, star (matEntry (irrRep G k) A τ) * (c • v).ofLp (e.symm τ) =
            c * (star (matEntry (irrRep G k) A τ) * v.ofLp (e.symm τ)) := fun τ => by
          change _ * (c * v.ofLp (e.symm τ)) = _; ring
        simp_rw [hrew, ← Finset.mul_sum, hv k A, mul_zero], add_mem' := fun {a b} h1 h2 k A => by
        have hrew : ∀ τ : G, star (matEntry (irrRep G k) A τ) * (a + b).ofLp (e.symm τ) =
            star (matEntry (irrRep G k) A τ) * a.ofLp (e.symm τ) +
              star (matEntry (irrRep G k) A τ) * b.ofLp (e.symm τ) := fun τ => by
          change _ * (a.ofLp (e.symm τ) + b.ofLp (e.symm τ)) = _; ring
        simp_rw [hrew, Finset.sum_add_distrib, h1 k A, h2 k A, add_zero] }
  have hW_inv : ∀ h : G, ∀ v ∈ W, (regRep G).actLin h v ∈ W := by
    intro h v hv k A
    have hact : ∀ τ : G, ((regRep G).actLin h v).ofLp (e.symm τ) = v.ofLp (e.symm (h⁻¹ * τ)) := by
      intro τ
      change ((regRep G).mat h *ᵥ v.ofLp) (e.symm τ) = _
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single (e.symm (h⁻¹ * τ))]
      · rw [regRep_mat_apply]
        have h1 : regEquiv G (e.symm τ) = h * regEquiv G (e.symm (h⁻¹ * τ)) := by
          change e (e.symm τ) = h * e (e.symm (h⁻¹ * τ))
          rw [e.apply_symm_apply, e.apply_symm_apply, mul_inv_cancel_left]
        rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), one_mul]
      · intro j _ hj
        rw [regRep_mat_apply]
        have hne : regEquiv G (e.symm τ) ≠ h * regEquiv G j := fun heq => by
          change e (e.symm τ) = h * e j at heq
          rw [e.apply_symm_apply] at heq
          exact hj (e.injective (by rw [e.apply_symm_apply, heq, inv_mul_cancel_left]))
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ _) hj
    simp_rw [hact]
    let eqv : G ≃ G := Equiv.mulLeft h
    have hchg : ∑ τ : G, star (matEntry (irrRep G k) A τ) * v.ofLp (e.symm (h⁻¹ * τ)) =
        ∑ σ : G, star (matEntry (irrRep G k) A (h * σ)) * v.ofLp (e.symm σ) := by
      refine (Fintype.sum_equiv eqv _ _ fun σ => ?_).symm
      simp [eqv]
    rw [hchg]
    have hshift : ∀ σ : G, matEntry (irrRep G k) A (h * σ) =
        matEntry (irrRep G k) (((irrRep G k).mat h)ᴴ * A) σ := fun σ =>
      matEntry_mul_left (irrRep G k) A h σ
    simp_rw [hshift]
    exact hv k (((irrRep G k).mat h)ᴴ * A)
  have hW_bot : W = ⊥ := by
    by_contra hne
    obtain ⟨σ, ι, _, hι_orth, _, hι_perp, hι_int⟩ := subrep_of_invariant (regRep G) W hW_inv hne
    obtain ⟨R⟩ := exists_rawDecomp σ.dim σ rfl
    have hlen : 0 < R.len := by
      by_contra h0
      have hl0 : R.len = 0 := by omega
      have hcomp := R.complete
      have hempty : (Finset.univ : Finset (Fin R.len)) = ∅ := by
        ext x; exact absurd (by omega : x.1 < 0) (Nat.not_lt_zero _)
      rw [hempty, Finset.sum_empty] at hcomp
      have h10 := congrArg (fun M : Matrix (Fin σ.dim) (Fin σ.dim) ℂ => M ⟨0, σ.dim_pos⟩ ⟨0, σ.dim_pos⟩) hcomp
      simp at h10
    let k0 : Fin R.len := ⟨0, hlen⟩
    let η := R.irrep k0
    obtain ⟨m, heqv⟩ := exists_equiv_irrRep (R.irred k0)
    obtain ⟨U, hU1, hU2, hintU⟩ := heqv
    let J : Matrix (Fin (regRep G).dim) (Fin (irrRep G m).dim) ℂ := ι * R.embed k0 * Uᴴ
    have hJ_orth : Jᴴ * J = 1 := by
      simp only [J, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ιᴴ ι, hι_orth, Matrix.one_mul,
        ← Matrix.mul_assoc (R.embed k0)ᴴ (R.embed k0), R.orth_self k0, Matrix.one_mul, hU2]
    have hJ_int : ∀ h : G, (regRep G).mat h * J = J * (irrRep G m).mat h := by
      intro h
      have hUinv : η.mat h * Uᴴ = Uᴴ * (irrRep G m).mat h := by
        have h1 := congrArg (fun M => Uᴴ * M * Uᴴ) (hintU h)
        rw [← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul,
          Matrix.mul_assoc Uᴴ, Matrix.mul_assoc ((irrRep G m).mat h), hU2, Matrix.mul_one] at h1
        exact h1
      calc (regRep G).mat h * (ι * R.embed k0 * Uᴴ)
          = ((regRep G).mat h * ι) * R.embed k0 * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = (ι * σ.mat h) * R.embed k0 * Uᴴ := by rw [hι_int h]
        _ = ι * (σ.mat h * R.embed k0) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = ι * (R.embed k0 * η.mat h) * Uᴴ := by rw [R.intertwine k0 h]
        _ = ι * R.embed k0 * (η.mat h * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = ι * R.embed k0 * (Uᴴ * (irrRep G m).mat h) := by rw [hUinv]
        _ = J * (irrRep G m).mat h := by simp only [J, Matrix.mul_assoc]
    let c0 : Fin (irrRep G m).dim := ⟨0, (irrRep G m).dim_pos⟩
    let v0 : EuclideanSpace ℂ (Fin (regRep G).dim) :=
      WithLp.toLp 2 (fun r => J r c0)
    have hv0_mem : v0 ∈ W := by
      rw [← Submodule.orthogonal_orthogonal W, Submodule.mem_orthogonal]
      intro u hu
      rw [← inner_conj_symm, map_eq_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      have hv_col : v0.ofLp = ι *ᵥ ((R.embed k0 * Uᴴ) *ᵥ Pi.single c0 1) := by
        ext r
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
        change J r c0 = (J *ᵥ Pi.single c0 1) r
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hv_col]
      have hdot : star (ι *ᵥ ((R.embed k0 * Uᴴ) *ᵥ Pi.single c0 1)) ⬝ᵥ u.ofLp =
          star ((R.embed k0 * Uᴴ) *ᵥ Pi.single c0 1) ⬝ᵥ (ιᴴ *ᵥ u.ofLp) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      rw [hdot, hι_perp u hu, dotProduct_zero]
    let A : Matrix (Fin (irrRep G m).dim) (Fin (irrRep G m).dim) ℂ :=
      Matrix.of fun a b => if a = c0 then J (e.symm 1) b else 0
    have hv0_eq : ∀ τ : G, v0.ofLp (e.symm τ) =
        ((1 / Real.sqrt ((irrRep G m).dim : ℝ) : ℝ) : ℂ) * matEntry (irrRep G m) A τ := by
      intro τ
      have hrow := congrArg (fun M => M (e.symm 1) c0) (hJ_int τ⁻¹)
      have hlhs : ((regRep G).mat τ⁻¹ * J) (e.symm 1) c0 = J (e.symm τ) c0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm τ)]
        · rw [regRep_mat_apply]
          have h1 : regEquiv G (e.symm 1) = τ⁻¹ * regEquiv G (e.symm τ) := by
            change e (e.symm 1) = τ⁻¹ * e (e.symm τ)
            rw [e.apply_symm_apply, e.apply_symm_apply, inv_mul_cancel]
          rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), one_mul]
        · intro r _ hr
          rw [regRep_mat_apply]
          have hne : regEquiv G (e.symm 1) ≠ τ⁻¹ * regEquiv G r := fun h => by
            change e (e.symm 1) = τ⁻¹ * e r at h
            rw [e.apply_symm_apply] at h
            have h' : τ = e r := by
              have hmul := congrArg (τ * ·) h
              simpa [mul_assoc] using hmul
            exact hr (e.injective (by rw [e.apply_symm_apply, h']))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrhs : (J * (irrRep G m).mat τ⁻¹) (e.symm 1) c0 = (A * ((irrRep G m).mat τ)ᴴ).trace := by
        rw [(irrRep G m).mat_inv]
        symm
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A, Matrix.of_apply]
        rw [Finset.sum_eq_single c0]
        · simp [Matrix.conjTranspose_apply]
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ => by simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hlhs, hrhs] at hrow
      unfold matEntry
      have hsq : Real.sqrt ((irrRep G m).dim : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (by exact_mod_cast (irrRep G m).dim_pos)).ne'
      rw [← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel hsq, Complex.ofReal_one, one_mul]
      exact hrow
    have hzero := hv0_mem m A
    have hsum_norm : ∑ τ : G, star (v0.ofLp (e.symm τ)) * v0.ofLp (e.symm τ) = 0 := by
      have h1 : ∀ τ : G, star (v0.ofLp (e.symm τ)) * v0.ofLp (e.symm τ) =
          ((1 / Real.sqrt ((irrRep G m).dim : ℝ) : ℝ) : ℂ) *
            (star (matEntry (irrRep G m) A τ) * v0.ofLp (e.symm τ)) := fun τ => by
        nth_rw 1 [hv0_eq τ]
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
      simp_rw [h1, ← Finset.mul_sum, hzero, mul_zero]
    have hsum_one : ∑ τ : G, star (v0.ofLp (e.symm τ)) * v0.ofLp (e.symm τ) = 1 := by
      rw [Fintype.sum_equiv e.symm _ (fun r : Fin (regRep G).dim => star (J r c0) * J r c0)
        (fun _ => rfl)]
      have h1 := congrArg (fun M => M c0 c0) hJ_orth
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
    rw [hsum_one] at hsum_norm
    exact one_ne_zero hsum_norm
  let vg : EuclideanSpace ℂ (Fin (regRep G).dim) := WithLp.toLp 2 (fun r => g (e r))
  have hvg_mem : vg ∈ W := by
    intro k A
    simp only [vg, e.apply_symm_apply]
    exact horth k A
  rw [hW_bot, Submodule.mem_bot] at hvg_mem
  funext τ
  have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin (regRep G).dim) => v.ofLp (e.symm τ)) hvg_mem
  change g (e (e.symm τ)) = 0 at h0
  rwa [e.apply_symm_apply] at h0

end URep

end FerroBridge

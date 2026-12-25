import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Matveev/DiscHeight.lean in lean-matveev-theorem v0.2.0
by Javier Cobos del Álamo and the lean-matveev-theorem contributors.
https://github.com/jcobosmeta/lean-matveev-theorem
The module and namespace have been localized for the finite-place proof.
Only the required determinant and height results are retained.
-/

open NumberField Module Matrix Finset

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Matveev.DiscHeight

section Hadamard

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- The product of `n` nonnegative reals with sum at most `n²` is at most `n^n`. -/
lemma prod_le_card_pow (z : κ → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hs : ∑ i, z i ≤ (Fintype.card κ : ℝ) ^ 2) :
    ∏ i, z i ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ := by
  rcases isEmpty_or_nonempty κ with h | h
  · simp
  have hn : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have h1 := Real.geom_mean_le_arith_mean univ (fun _ : κ ↦ (1 : ℝ)) z (fun _ _ ↦ zero_le_one)
    (by simpa using hn) (fun i _ ↦ hz i)
  simp only [Real.rpow_one, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
  have hP : 0 ≤ ∏ i, z i := prod_nonneg fun i _ ↦ hz i
  have h2 : (∏ i, z i) ^ ((Fintype.card κ : ℝ)⁻¹) ≤ Fintype.card κ := by
    refine h1.trans ?_
    rw [div_le_iff₀ hn, ← sq]
    exact hs
  calc ∏ i, z i = ((∏ i, z i) ^ ((Fintype.card κ : ℝ)⁻¹)) ^ Fintype.card κ :=
        (Real.rpow_inv_natCast_pow hP Fintype.card_ne_zero).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hP _) h2 _

open scoped ComplexOrder in
/-- **Hadamard's inequality** for a matrix with entries of absolute value at most `1`. -/
lemma norm_det_sq_le_one (B : Matrix κ κ ℂ) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ‖B.det‖ ^ 2 ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ := by
  have hG := posSemidef_self_mul_conjTranspose B
  have hdet : (B * Bᴴ).det = ((‖B.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have htr : (B * Bᴴ).trace = ((∑ i, ∑ j, ‖B i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have h1 : ‖B.det‖ ^ 2 = ∏ i, hG.1.eigenvalues i := by
    have h := hG.1.det_eq_prod_eigenvalues
    rw [hdet] at h
    apply Complex.ofReal_injective
    rw [h]
    push_cast
    rfl
  have h2 : ∑ i, ∑ j, ‖B i j‖ ^ 2 = ∑ i, hG.1.eigenvalues i := by
    have h := hG.1.trace_eq_sum_eigenvalues
    rw [htr] at h
    apply Complex.ofReal_injective
    rw [h]
    push_cast
    rfl
  rw [h1]
  refine prod_le_card_pow _ hG.eigenvalues_nonneg ?_
  rw [← h2]
  calc ∑ i, ∑ j, ‖B i j‖ ^ 2 ≤ ∑ _i : κ, ∑ _j : κ, (1 : ℝ) := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        exact pow_le_one₀ (norm_nonneg _) (hB i j)
    _ = _ := by simp [sq]

/-- **Hadamard's inequality**, for a matrix whose row `i` has entries of absolute value at most
`c_i`. -/
lemma norm_det_sq_le (A : Matrix κ κ ℂ) (c : κ → ℝ) (hc : ∀ i, 0 < c i)
    (hA : ∀ i j, ‖A i j‖ ≤ c i) :
    ‖A.det‖ ^ 2 ≤ (Fintype.card κ : ℝ) ^ Fintype.card κ * (∏ i, c i) ^ 2 := by
  set B : Matrix κ κ ℂ := of fun i j ↦ ((c i)⁻¹ : ℂ) * A i j with hBdef
  have hAB : A = of fun i j ↦ (c i : ℂ) * B i j := by
    ext i j
    have : (c i : ℂ) ≠ 0 := by exact_mod_cast (hc i).ne'
    simp [hBdef, this]
  have hB : ∀ i j, ‖B i j‖ ≤ 1 := fun i j ↦ by
    rw [hBdef, of_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hc i), inv_mul_le_iff₀ (hc i), mul_one]
    exact hA i j
  have hP : 0 ≤ ∏ i, c i := prod_nonneg fun i _ ↦ (hc i).le
  have hdet : ‖A.det‖ = (∏ i, c i) * ‖B.det‖ := by
    rw [hAB, det_mul_column, norm_mul, norm_prod]
    congr 1
    refine prod_congr rfl fun i _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc i)]
  rw [hdet, mul_pow, mul_comm]
  gcongr
  exact norm_det_sq_le_one B hB

end Hadamard

section Discr

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- The matrix `σ(w_τ)`. -/
noncomputable def emb (w : (K →+* ℂ) → K) : Matrix (K →+* ℂ) (K →+* ℂ) ℂ :=
  of fun σ τ ↦ σ (w τ)

lemma emb_sum (b : (K →+* ℂ) → K) (M : Matrix (K →+* ℂ) (K →+* ℂ) ℤ) :
    emb (fun τ ↦ ∑ ρ, (M ρ τ : K) * b ρ) = emb b * M.map (fun z ↦ (z : ℂ)) := by
  ext σ τ
  simp [emb, Matrix.mul_apply, mul_comm]

open scoped Classical in
/-- If the `w_τ` lie in the ideal `I`, then `|Δ_K| N(I)² ≤ |det σ(w_τ)|²`, unless the determinant
is `0`. -/
lemma discr_mul_absNorm_sq_le (I : Ideal (𝓞 K)) (w : (K →+* ℂ) → 𝓞 K) (hw : ∀ τ, w τ ∈ I)
    (hdet : (emb fun τ ↦ (w τ : K)).det ≠ 0) :
    |(discr K : ℝ)| * (Ideal.absNorm I : ℝ) ^ 2 ≤ ‖(emb fun τ ↦ (w τ : K)).det‖ ^ 2 := by
  have hI : I ≠ ⊥ := by
    rintro rfl
    apply hdet
    obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    refine det_eq_zero_of_column_eq_zero τ fun σ ↦ ?_
    have : w τ = 0 := by simpa using hw τ
    simp [emb, this]
  let b : Basis (K →+* ℂ) ℤ (𝓞 K) := (RingOfIntegers.basis K).reindex (equivReindex K).symm
  let bI : Basis (K →+* ℂ) ℤ I := Ideal.selfBasis b I hI
  let P : Matrix (K →+* ℂ) (K →+* ℂ) ℤ := b.toMatrix ((↑) ∘ bI)
  let M : Matrix (K →+* ℂ) (K →+* ℂ) ℤ := bI.toMatrix fun τ ↦ ⟨w τ, hw τ⟩
  have h1 : (emb fun τ ↦ (w τ : K)) = emb (fun ρ ↦ ((bI ρ : 𝓞 K) : K)) * M.map (fun z ↦ (z : ℂ)) := by
    rw [← emb_sum]
    congr 1
    funext τ
    have h := bI.sum_repr ⟨w τ, hw τ⟩
    have h' := congrArg (fun x : I ↦ ((x : 𝓞 K) : K)) h
    simp only [Submodule.coe_sum, map_sum] at h'
    rw [← h']
    refine sum_congr rfl fun ρ _ ↦ ?_
    simp [M, Basis.toMatrix_apply]
  have h2 : emb (fun ρ ↦ ((bI ρ : 𝓞 K) : K)) = emb (fun ρ ↦ ((b ρ : 𝓞 K) : K)) * P.map (fun z ↦ (z : ℂ)) := by
    rw [← emb_sum]
    congr 1
    funext τ
    have h := b.sum_repr (bI τ : 𝓞 K)
    have h' := congrArg (fun x : 𝓞 K ↦ (x : K)) h
    simp only [map_sum] at h'
    rw [← h']
    refine sum_congr rfl fun ρ _ ↦ ?_
    simp [P, Basis.toMatrix_apply]
  have h3 : ‖(emb (fun ρ ↦ ((b ρ : 𝓞 K) : K))).det‖ ^ 2 = |(discr K : ℝ)| := by
    have h := discr_eq_basisMatrix_det_sq K
    have hB : emb (fun ρ ↦ ((b ρ : 𝓞 K) : K)) = (basisMatrix K)ᵀ := by
      ext σ τ
      simp [emb, b]
    rw [hB, det_transpose, ← norm_pow, ← h, Complex.norm_intCast]
  have hcast : ∀ Q : Matrix (K →+* ℂ) (K →+* ℂ) ℤ,
      (Q.map (fun z ↦ (z : ℂ))).det = ((Q.det : ℤ) : ℂ) := fun Q ↦
    (Int.cast_det (R := ℂ) Q).symm
  have hP : ‖((P.det : ℤ) : ℂ)‖ = Ideal.absNorm I := by
    have h := Ideal.natAbs_det_basis_change b I bI
    rw [← h, Complex.norm_intCast, Basis.det_apply, Nat.cast_natAbs, Int.cast_abs]
  rw [h1, h2, det_mul, det_mul, hcast, hcast] at hdet ⊢
  have hM0 : M.det ≠ 0 := fun h ↦ hdet (by simp [h])
  have hM : (1 : ℝ) ≤ ‖((M.det : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hM0
  rw [norm_mul, norm_mul, mul_pow, mul_pow, h3, hP]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hM)

end Discr

section Main

variable {K : Type*} [Field K] [NumberField K]

/-- The infinite part of the height as a product over the embeddings. -/
lemma prod_infinitePlace_eq (x : K) :
    ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult = ∏ σ : K →+* ℂ, max ‖σ x‖ 1 := by
  classical
  rw [← prod_fiberwise univ InfinitePlace.mk (fun σ : K →+* ℂ ↦ max ‖σ x‖ 1)]
  refine prod_congr rfl fun v _ ↦ ?_
  have h : ∀ σ ∈ univ.filter (fun σ : K →+* ℂ ↦ InfinitePlace.mk σ = v),
      max ‖σ x‖ 1 = max (v x) 1 := fun σ hσ ↦ by
    rw [← (mem_filter.mp hσ).2, InfinitePlace.apply]
  rw [prod_congr rfl h, prod_const, InfinitePlace.card_filter_mk_eq]

open Height in
/-- If `n x = a` is integral and `N((n, a)) = n^{D−1}`, then `n` is the finite part of the height
of `x`. -/
lemma mulHeight₁_eq_mul (x : K) {n : ℕ} (hn : n ≠ 0) {a : 𝓞 K} (ha : (n : K) * x = a)
    (hN : (Ideal.span {(n : 𝓞 K), a}).absNorm = n ^ (finrank ℚ K - 1)) :
    mulHeight₁ x = n * ∏ σ : K →+* ℂ, max ‖σ x‖ 1 := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set t : Fin 2 → 𝓞 K := ![a, (n : 𝓞 K)] with ht
  have hx : x = (a : K) / n := by rw [← ha]; field_simp
  have eK : ![(a : K), (n : K)] = fun i ↦ (t i : K) := by
    funext i; fin_cases i <;> simp [t]
  have h0K : (fun i ↦ (t i : K)) ≠ 0 := fun h ↦ hnK (by simpa [t] using congrFun h 1)
  have hf := absNorm_mul_finprod_finitePlace_eq_one (x := t) (fun h ↦ h0K (by
    funext i; simp [h]))
  have hspan : Ideal.span (Set.range t) = Ideal.span {(n : 𝓞 K), a} := by
    rw [ht, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Set.pair_comm]
  rw [hspan, hN] at hf
  have hfin : ∏ᶠ v : FinitePlace K, ⨆ i, v (t i : K) = ((n : ℝ) ^ (finrank ℚ K - 1))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by exact_mod_cast hf)
  have hinf : ∏ v : InfinitePlace K, (⨆ i, v (t i : K)) ^ v.mult =
      (n : ℝ) ^ finrank ℚ K * ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
    rw [← InfinitePlace.sum_mult_eq (K := K), ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ ↦ ?_
    rw [← mul_pow]
    congr 1
    have hvn : v (n : K) = n := by
      rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    have hs : (⨆ i, v (t i : K)) = max (v (a : K)) (v (n : K)) := by
      rw [← Finset.sup'_univ_eq_ciSup]
      simp [t, Fin.univ_succ, Finset.sup'_insert]
    rw [hs, ← ha, map_mul, hvn, mul_max_of_nonneg _ _ (Nat.cast_nonneg n), mul_one]
  have hD : 0 < finrank ℚ K := finrank_pos
  rw [← prod_infinitePlace_eq]
  nth_rewrite 1 [hx]
  rw [mulHeight₁_div_eq_mulHeight, eK, NumberField.mulHeight_eq h0K, hfin, hinf]
  obtain ⟨d, hd⟩ : ∃ d, finrank ℚ K = d + 1 := ⟨finrank ℚ K - 1, by omega⟩
  rw [hd, Nat.add_sub_cancel, pow_succ]
  field_simp

open scoped Classical in
/-- The determinant of the embeddings of a basis is not zero. -/
lemma det_emb_ne_zero (w : (K →+* ℂ) → K) (hw : LinearIndependent ℚ w) : (emb w).det ≠ 0 := by
  have hcard : Fintype.card (K →+* ℂ) = finrank ℚ K := Embeddings.card K ℂ
  let b := basisOfLinearIndependentOfCardEqFinrank hw hcard
  have hb : (b : (K →+* ℂ) → K) = w := coe_basisOfLinearIndependentOfCardEqFinrank hw hcard
  have h1 := Algebra.discr_not_zero_of_basis ℚ b
  have h2 := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ w
    (RingHom.equivRatAlgHom K ℂ)
  have h3 : Algebra.embeddingsMatrixReindex ℚ ℂ w (RingHom.equivRatAlgHom K ℂ) = (emb w)ᵀ := by
    ext σ τ
    simp [Algebra.embeddingsMatrixReindex, emb]
  rw [hb] at h1
  rw [h3, det_transpose] at h2
  intro h
  rw [h, zero_pow two_ne_zero] at h2
  exact h1 ((map_eq_zero_iff _ (algebraMap ℚ ℂ).injective).mp h2)

end Main
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Matveev.DiscHeight

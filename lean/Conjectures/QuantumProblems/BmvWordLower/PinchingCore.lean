import Mathlib
import Conjectures.QuantumProblems.BmvWordLower.Defs

/-!
Core linear algebra, monic polynomial root continuity, and upper-half-plane
holomorphicity of the spectral trace function for the planar pinching formula
(Dinh--Le--Vuong, arXiv:2610.31851; Saturnboots 2026 Appendix A).
-/

open scoped ComplexOrder Matrix BigOperators Classical
open MeasureTheory Filter Topology Polynomial Complex

noncomputable section
namespace Conjectures.QuantumProblems.BmvWordLower
namespace PinchingInternal

lemma cont_sum {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma contOn_sum {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → α → E) {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a u ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a u, f i x) = fun x => f a x + ∑ i ∈ u, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma sum_subtype_pred {d : ℕ} (p : Fin d → Prop) [DecidablePred p] (f : Fin d → ℂ) :
    ∑ k : {i : Fin d // p i}, f k.1 = ∑ k : Fin d, if p k then f k else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f).symm

/-! ### Section 1: Simultaneous Pinching Eigenbasis and Spectral Bounds -/

lemma unitary_col_norm_sq {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin d) :
    ∑ i : Fin d, ‖U.val i j‖ ^ 2 = 1 := by
  have hu : star U.val * U.val = 1 := Unitary.coe_star_mul_self U
  have h1 : (star U.val * U.val) j j = 1 := by rw [hu, Matrix.one_apply_eq]
  have h2 : ((star U.val * U.val) j j).re = 1 := by rw [h1]; simp
  rw [Matrix.mul_apply] at h2
  have h3 : (∑ i : Fin d, (star U.val) j i * U.val i j).re =
      ∑ i : Fin d, ‖U.val i j‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.star_apply, RCLike.star_def]
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  linarith

lemma star_mulVec_dot_self {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (v : Fin d → ℂ) :
    star (star U.val *ᵥ v) ⬝ᵥ (star U.val *ᵥ v) = star v ⬝ᵥ v := by
  have hUU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.star_apply, RCLike.star_def,
    map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have h1 : ∀ x : Fin d,
      (∑ y : Fin d, U.val y x * starRingEnd ℂ (v y)) *
        (∑ z : Fin d, starRingEnd ℂ (U.val z x) * v z) =
      ∑ y : Fin d, ∑ z : Fin d,
        starRingEnd ℂ (v y) * (U.val y x * starRingEnd ℂ (U.val z x)) * v z := by
    intro x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  have h2 : ∀ z : Fin d,
      (∑ x : Fin d, starRingEnd ℂ (v y) * (U.val y x * starRingEnd ℂ (U.val z x)) * v z) =
      starRingEnd ℂ (v y) * (U.val * star U.val) y z * v z := by
    intro z
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.star_apply, RCLike.star_def]
  simp_rw [h2, hUU, Matrix.one_apply]
  simp

lemma dot_mul_diag_mul_star {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (D : Fin d → ℂ) (v : Fin d → ℂ) :
    star v ⬝ᵥ ((U * Matrix.diagonal D * star U) *ᵥ v) =
      star (star U *ᵥ v) ⬝ᵥ (Matrix.diagonal D *ᵥ (star U *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.star_apply, RCLike.star_def,
    map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hdiag_sum : ∀ (j : Fin d) (g : Fin d → ℂ),
      ∑ l : Fin d, Matrix.diagonal D j l * g l = D j * g j := by
    intro j g
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  simp_rw [hdiag_sum]
  have hL : ∀ i : Fin d,
      starRingEnd ℂ (v i) * ∑ j : Fin d, U i j * (D j * ∑ k : Fin d, starRingEnd ℂ (U k j) * v k) =
      ∑ j : Fin d, (starRingEnd ℂ (v i) * U i j) *
        (D j * ∑ k : Fin d, starRingEnd ℂ (U k j) * v k) := by
    intro i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

lemma hermitian_quad_form_bounds {d : ℕ} (hd : 0 < d) {M : Mat d} (hM : M.IsHermitian)
    (v : Fin d → ℂ) (hv : ∑ i : Fin d, ‖v i‖ ^ 2 = 1) :
    specMin hd hM ≤ (star v ⬝ᵥ M *ᵥ v).re ∧ (star v ⬝ᵥ M *ᵥ v).re ≤ specMax hd hM := by
  set U : Matrix.unitaryGroup (Fin d) ℂ := hM.eigenvectorUnitary
  set w : Fin d → ℂ := star U.val *ᵥ v
  have hw_norm : ∑ j : Fin d, ‖w j‖ ^ 2 = 1 := by
    have hdot : star w ⬝ᵥ w = star v ⬝ᵥ v := star_mulVec_dot_self U v
    have hre : (star w ⬝ᵥ w).re = (star v ⬝ᵥ v).re := congrArg Complex.re hdot
    have hrew : (star w ⬝ᵥ w).re = ∑ j : Fin d, ‖w j‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hrev : (star v ⬝ᵥ v).re = ∑ i : Fin d, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    linarith
  have hquad : (star v ⬝ᵥ M *ᵥ v).re = ∑ j : Fin d, hM.eigenvalues j * ‖w j‖ ^ 2 := by
    have hspec : M = U.val * Matrix.diagonal (fun j => (hM.eigenvalues j : ℂ)) * star U.val := by
      simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hM.spectral_theorem
    have h1 : star v ⬝ᵥ M *ᵥ v =
        star w ⬝ᵥ Matrix.diagonal (fun j => (hM.eigenvalues j : ℂ)) *ᵥ w := by
      conv_lhs => rw [hspec]
      exact dot_mul_diag_mul_star U.val (fun j => (hM.eigenvalues j : ℂ)) v
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : starRingEnd ℂ (w j) * ((hM.eigenvalues j : ℂ) * w j) =
        (hM.eigenvalues j : ℂ) * (w j * starRingEnd ℂ (w j)) := by ring
    rw [this, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [hquad]
  constructor
  · calc specMin hd hM = specMin hd hM * ∑ j : Fin d, ‖w j‖ ^ 2 := by rw [hw_norm, mul_one]
      _ = ∑ j : Fin d, specMin hd hM * ‖w j‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ j : Fin d, hM.eigenvalues j * ‖w j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (specMin_le_eigenvalues hd hM j) (sq_nonneg _)
  · calc ∑ j : Fin d, hM.eigenvalues j * ‖w j‖ ^ 2
        ≤ ∑ j : Fin d, specMax hd hM * ‖w j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_right (eigenvalues_le_specMax hd hM j) (sq_nonneg _)
      _ = specMax hd hM * ∑ j : Fin d, ‖w j‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = specMax hd hM := by rw [hw_norm, mul_one]

/-- Block-diagonal matrix built from matrices on each level set of `a_vec`. -/
def blockDiagMat {d : ℕ} (a_vec : Fin d → ℝ)
    (Wblock : ∀ lam : ℝ, Matrix {i : Fin d // a_vec i = lam} {i : Fin d // a_vec i = lam} ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j =>
    if h : a_vec i = a_vec j then Wblock (a_vec i) ⟨i, rfl⟩ ⟨j, h.symm⟩ else 0

lemma blockDiagMat_apply_eq_lam {d : ℕ} (a_vec : Fin d → ℝ)
    (Wblock : ∀ lam : ℝ, Matrix {i : Fin d // a_vec i = lam} {i : Fin d // a_vec i = lam} ℂ)
    {lam : ℝ} {i j : Fin d} (hi : a_vec i = lam) (hj : a_vec j = lam) :
    blockDiagMat a_vec Wblock i j = Wblock lam ⟨i, hi⟩ ⟨j, hj⟩ := by
  subst hi
  simp [blockDiagMat, hj]

lemma blockDiagMat_apply_ne {d : ℕ} (a_vec : Fin d → ℝ)
    (Wblock : ∀ lam : ℝ, Matrix {i : Fin d // a_vec i = lam} {i : Fin d // a_vec i = lam} ℂ)
    {i j : Fin d} (h : a_vec i ≠ a_vec j) :
    blockDiagMat a_vec Wblock i j = 0 := by
  simp [blockDiagMat, h]

lemma blockDiagMat_mem_unitaryGroup {d : ℕ} (a_vec : Fin d → ℝ)
    (Wblock : ∀ lam : ℝ, Matrix.unitaryGroup {i : Fin d // a_vec i = lam} ℂ) :
    blockDiagMat a_vec (fun lam => (Wblock lam).val) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : a_vec i = a_vec j
  · have hzero : ∑ k : Fin d,
        (star (blockDiagMat a_vec fun lam => (Wblock lam).val)) i k *
          blockDiagMat a_vec (fun lam => (Wblock lam).val) k j =
        ∑ k : Fin d, if a_vec k = a_vec i then
          (star (blockDiagMat a_vec fun lam => (Wblock lam).val)) i k *
            blockDiagMat a_vec (fun lam => (Wblock lam).val) k j else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hki : a_vec k = a_vec i
      · simp [hki]
      · simp only [hki, ↓reduceIte, Matrix.star_apply]
        rw [blockDiagMat_apply_ne a_vec _ hki, star_zero, zero_mul]
    rw [hzero, ← sum_subtype_pred (fun k => a_vec k = a_vec i)]
    have hterm : ∑ k : {k : Fin d // a_vec k = a_vec i},
        (star (blockDiagMat a_vec fun lam => (Wblock lam).val)) i k.1 *
          blockDiagMat a_vec (fun lam => (Wblock lam).val) k.1 j =
        ∑ k : {k : Fin d // a_vec k = a_vec i},
          (star (Wblock (a_vec i)).val) ⟨i, rfl⟩ k * (Wblock (a_vec i)).val k ⟨j, hij.symm⟩ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.star_apply]
      rw [blockDiagMat_apply_eq_lam a_vec _ k.2 rfl,
        blockDiagMat_apply_eq_lam a_vec _ k.2 hij.symm]
    rw [hterm, ← Matrix.mul_apply, Unitary.coe_star_mul_self (Wblock (a_vec i)), Matrix.one_apply]
    by_cases hje : i = j
    · subst hje; simp
    · have hne : (⟨i, rfl⟩ : {k : Fin d // a_vec k = a_vec i}) ≠ ⟨j, hij.symm⟩ :=
        fun h => hje (congrArg Subtype.val h)
      simp [hje, hne]
  · have hne : i ≠ j := fun h => hij (congrArg a_vec h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : a_vec k = a_vec i
    · have hkj : a_vec k ≠ a_vec j := fun h => hij (hki.symm.trans h)
      rw [blockDiagMat_apply_ne a_vec _ hkj, mul_zero]
    · rw [Matrix.star_apply, blockDiagMat_apply_ne a_vec _ hki, star_zero, zero_mul]

lemma blockDiagMat_comm_diagonal {d : ℕ} (a_vec : Fin d → ℝ)
    (M : ∀ lam : ℝ, Matrix {i : Fin d // a_vec i = lam} {i : Fin d // a_vec i = lam} ℂ) :
    blockDiagMat a_vec M * Matrix.diagonal (fun i => (a_vec i : ℂ)) =
      Matrix.diagonal (fun i => (a_vec i : ℂ)) * blockDiagMat a_vec M := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : a_vec i = a_vec j
  · rw [h, mul_comm]
  · rw [blockDiagMat_apply_ne a_vec _ h, zero_mul, mul_zero]

lemma blockDiagMat_conj_eq_block {d : ℕ} (a_vec : Fin d → ℝ)
    (W : ∀ lam : ℝ, Matrix {i : Fin d // a_vec i = lam} {i : Fin d // a_vec i = lam} ℂ)
    (B' : Matrix (Fin d) (Fin d) ℂ) {i j : Fin d} (hij : a_vec i = a_vec j) :
    (star (blockDiagMat a_vec W) * B' * blockDiagMat a_vec W) i j =
      (star (W (a_vec i)) * (Matrix.of fun x y : {k : Fin d // a_vec k = a_vec i} => B' x.1 y.1) *
        W (a_vec i)) ⟨i, rfl⟩ ⟨j, hij.symm⟩ := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hzero : ∑ k : Fin d, (star (blockDiagMat a_vec W) * B') i k * blockDiagMat a_vec W k j =
      ∑ k : Fin d, if a_vec k = a_vec i then
        (star (blockDiagMat a_vec W) * B') i k * blockDiagMat a_vec W k j else 0 := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hki : a_vec k = a_vec i
    · simp [hki]
    · have hkj : a_vec k ≠ a_vec j := fun h => hki (h.trans hij.symm)
      simp only [hki, ↓reduceIte]
      rw [blockDiagMat_apply_ne a_vec _ hkj, mul_zero]
  rw [hzero, ← sum_subtype_pred (fun k => a_vec k = a_vec i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [blockDiagMat_apply_eq_lam a_vec _ k.2 hij.symm]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hzl : ∑ l : Fin d, (star (blockDiagMat a_vec W)) i l * B' l k.1 =
      ∑ l : Fin d, if a_vec l = a_vec i then
        (star (blockDiagMat a_vec W)) i l * B' l k.1 else 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hli : a_vec l = a_vec i
    · simp [hli]
    · simp only [hli, ↓reduceIte, Matrix.star_apply]
      rw [blockDiagMat_apply_ne a_vec _ hli, star_zero, zero_mul]
  rw [hzl, ← sum_subtype_pred (fun l => a_vec l = a_vec i)]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.star_apply, Matrix.of_apply]
  rw [blockDiagMat_apply_eq_lam a_vec _ l.2 rfl]

lemma col_quad_eq_diag_entry {d : ℕ} (U B : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    star (fun k => U k i) ⬝ᵥ B *ᵥ (fun k => U k i) = (star U * B * U) i i := by
  simp only [dotProduct, Matrix.mul_apply, Matrix.mulVec, Pi.star_apply, Matrix.star_apply]
  have h1 : ∀ k : Fin d,
      star (U k i) * ∑ l : Fin d, B k l * U l i =
        ∑ l : Fin d, star (U k i) * B k l * U l i := by
    intro k; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_mul]

/-- Block-diagonal simultaneous eigenbasis for `A` and its pinching of `B`. -/
lemma exists_pinching_basis {d : ℕ} (hd : 0 < d) {A B : Mat d}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ (U : Matrix.unitaryGroup (Fin d) ℂ) (a_vec d_vec : Fin d → ℝ),
      A = U.val * Matrix.diagonal (fun i => (a_vec i : ℂ)) * star U.val ∧
      (∀ i j : Fin d, a_vec i = a_vec j →
        (star U.val * B * U.val) i j = if i = j then (d_vec i : ℂ) else 0) ∧
      (∀ i : Fin d, specMin hd hA ≤ a_vec i ∧ a_vec i ≤ specMax hd hA) ∧
      (∀ i : Fin d, specMin hd hB ≤ d_vec i ∧ d_vec i ≤ specMax hd hB) := by
  set V : Matrix.unitaryGroup (Fin d) ℂ := hA.eigenvectorUnitary
  set a_vec : Fin d → ℝ := hA.eigenvalues
  set B' : Matrix (Fin d) (Fin d) ℂ := star V.val * B * V.val
  have hB' : B'.IsHermitian := by
    change B'ᴴ = B'
    simp only [B', Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, hB.eq, Matrix.mul_assoc]
  let S (lam : ℝ) := {i : Fin d // a_vec i = lam}
  let Bblock (lam : ℝ) : Matrix (S lam) (S lam) ℂ := Matrix.of fun i j => B' i.1 j.1
  have hBblock : ∀ lam : ℝ, (Bblock lam).IsHermitian := by
    intro lam
    ext i j
    have hij : B'ᴴ i.1 j.1 = B' i.1 j.1 := congrFun (congrFun hB'.eq i.1) j.1
    change (starRingEnd ℂ) (B' j.1 i.1) = B' i.1 j.1
    simpa [Matrix.conjTranspose_apply] using hij
  let Wblock (lam : ℝ) : Matrix.unitaryGroup (S lam) ℂ := (hBblock lam).eigenvectorUnitary
  let dblock (lam : ℝ) : S lam → ℝ := (hBblock lam).eigenvalues
  let W : Matrix.unitaryGroup (Fin d) ℂ :=
    ⟨blockDiagMat a_vec (fun lam => (Wblock lam).val), blockDiagMat_mem_unitaryGroup a_vec Wblock⟩
  let U : Matrix.unitaryGroup (Fin d) ℂ := V * W
  let d_vec : Fin d → ℝ := fun i => dblock (a_vec i) ⟨i, rfl⟩
  have hUval : U.val = V.val * W.val := rfl
  have hUstar : star U.val = star W.val * star V.val := by rw [hUval, star_mul]
  have hA_diag : A = U.val * Matrix.diagonal (fun i => (a_vec i : ℂ)) * star U.val := by
    have hspec : A = V.val * Matrix.diagonal (fun i => (a_vec i : ℂ)) * star V.val := by
      simpa [V, a_vec, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
    have hWW : W.val * star W.val = 1 := Unitary.coe_mul_star_self W
    have hW_comm : W.val * Matrix.diagonal (fun i => (a_vec i : ℂ)) =
        Matrix.diagonal (fun i => (a_vec i : ℂ)) * W.val :=
      blockDiagMat_comm_diagonal a_vec (fun lam => (Wblock lam).val)
    rw [hUstar, hUval]
    calc A = V.val * Matrix.diagonal (fun i => (a_vec i : ℂ)) * star V.val := hspec
      _ = V.val * (Matrix.diagonal (fun i => (a_vec i : ℂ)) * (W.val * star W.val)) * star V.val := by
          rw [hWW, Matrix.mul_one]
      _ = V.val * ((Matrix.diagonal (fun i => (a_vec i : ℂ)) * W.val) * star W.val) * star V.val := by
          rw [Matrix.mul_assoc (Matrix.diagonal (fun i => (a_vec i : ℂ))) W.val (star W.val)]
      _ = V.val * ((W.val * Matrix.diagonal (fun i => (a_vec i : ℂ))) * star W.val) * star V.val := by
          rw [hW_comm]
      _ = (V.val * W.val) * Matrix.diagonal (fun i => (a_vec i : ℂ)) * (star W.val * star V.val) := by
          simp only [Matrix.mul_assoc]
  have hB_pinch : ∀ i j : Fin d, a_vec i = a_vec j →
      (star U.val * B * U.val) i j = if i = j then (d_vec i : ℂ) else 0 := by
    intro i j hij
    have hrel : star U.val * B * U.val = star W.val * B' * W.val := by
      rw [hUstar, hUval]; simp only [B', Matrix.mul_assoc]
    rw [hrel]
    have hblk := blockDiagMat_conj_eq_block a_vec (fun lam => (Wblock lam).val) B' hij
    change (star (blockDiagMat a_vec fun lam => (Wblock lam).val) * B' *
      blockDiagMat a_vec fun lam => (Wblock lam).val) i j = _
    rw [hblk]
    have hspec_blk : star (Wblock (a_vec i)).val * Bblock (a_vec i) * (Wblock (a_vec i)).val =
        Matrix.diagonal (fun t : S (a_vec i) => (dblock (a_vec i) t : ℂ)) := by
      have hs : Bblock (a_vec i) = (Wblock (a_vec i)).val *
          Matrix.diagonal (fun t : S (a_vec i) => (dblock (a_vec i) t : ℂ)) *
          star (Wblock (a_vec i)).val := by
        simpa [Wblock, dblock, Unitary.conjStarAlgAut_apply, Function.comp_def] using
          (hBblock (a_vec i)).spectral_theorem
      have hws : star (Wblock (a_vec i)).val * (Wblock (a_vec i)).val = 1 :=
        Unitary.coe_star_mul_self (Wblock (a_vec i))
      conv_lhs => rw [hs]
      calc star (Wblock (a_vec i)).val *
            ((Wblock (a_vec i)).val *
              Matrix.diagonal (fun t : S (a_vec i) => (dblock (a_vec i) t : ℂ)) *
              star (Wblock (a_vec i)).val) *
            (Wblock (a_vec i)).val
          = (star (Wblock (a_vec i)).val * (Wblock (a_vec i)).val) *
            Matrix.diagonal (fun t : S (a_vec i) => (dblock (a_vec i) t : ℂ)) *
            (star (Wblock (a_vec i)).val * (Wblock (a_vec i)).val) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun t : S (a_vec i) => (dblock (a_vec i) t : ℂ)) := by
            rw [hws, Matrix.one_mul, Matrix.mul_one]
    change (star (Wblock (a_vec i)).val * Bblock (a_vec i) * (Wblock (a_vec i)).val)
      ⟨i, rfl⟩ ⟨j, hij.symm⟩ = _
    rw [hspec_blk, Matrix.diagonal_apply]
    by_cases hje : i = j
    · subst hje; simp [d_vec]
    · have hne : (⟨i, rfl⟩ : S (a_vec i)) ≠ ⟨j, hij.symm⟩ :=
        fun h => hje (congrArg Subtype.val h)
      simp [hje, hne]
  refine ⟨U, a_vec, d_vec, hA_diag, hB_pinch, ?_, ?_⟩
  · intro i
    exact ⟨specMin_le_eigenvalues hd hA i, eigenvalues_le_specMax hd hA i⟩
  · intro i
    have hdiag : (star U.val * B * U.val) i i = (d_vec i : ℂ) := by
      simpa using hB_pinch i i rfl
    have hquad : (star (fun k => U.val k i) ⬝ᵥ B *ᵥ (fun k => U.val k i)).re = d_vec i := by
      rw [col_quad_eq_diag_entry U.val B i, hdiag, Complex.ofReal_re]
    rw [← hquad]
    exact hermitian_quad_form_bounds hd hB (fun k => U.val k i) (unitary_col_norm_sq U i)

/-! ### Section 2: Monic Polynomial Root Localization and Continuity -/

lemma monic_eq_prod_roots (p : ℂ[X]) (hp : p.Monic) :
    (p.roots.map fun r => X - C r).prod = p := by
  have hcards : p.roots.card = p.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)
  exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcards

lemma monic_roots_card (p : ℂ[X]) : p.roots.card = p.natDegree :=
  Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p)

lemma eval_derivative_div_prod_linear (s : Multiset ℂ) (w : ℂ) (hw : ∀ r ∈ s, w ≠ r) :
    ((s.map fun r => X - C r).prod.derivative.eval w) /
      ((s.map fun r => X - C r).prod.eval w) =
    (s.map fun r => (w - r)⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : w - a ≠ 0 := sub_ne_zero.mpr (hw a (Multiset.mem_cons_self a s))
    have hs : ∀ r ∈ s, w ≠ r := fun r hr => hw r (Multiset.mem_cons_of_mem hr)
    have hprod_ne : (s.map fun r => X - C r).prod.eval w ≠ 0 := by
      rw [Polynomial.eval_multiset_prod]
      intro h0
      rw [Multiset.prod_eq_zero_iff] at h0
      rcases Multiset.mem_map.mp h0 with ⟨q, hq, hq0⟩
      rcases Multiset.mem_map.mp hq with ⟨r, hr, rfl⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq0
      exact hs r hr hq0
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [add_div, div_mul_cancel_right₀ hprod_ne, mul_div_mul_left _ _ ha, ih hs]

lemma eval_derivative_div_monic (p : ℂ[X]) (hp : p.Monic) (w : ℂ) (hw : p.eval w ≠ 0) :
    p.derivative.eval w / p.eval w = (p.roots.map fun r => (w - r)⁻¹).sum := by
  have hprod := monic_eq_prod_roots p hp
  have hne : ∀ r ∈ p.roots, w ≠ r := by
    intro r hr hwr
    subst hwr
    exact hw (Polynomial.isRoot_of_mem_roots hr)
  conv_lhs => rw [← hprod]
  exact eval_derivative_div_prod_linear p.roots w hne

lemma cauchy_root_bound (p : ℂ[X]) (hp : p.Monic) (w : ℂ) (hw : p.eval w = 0) :
    ‖w‖ ≤ 1 + ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ := by
  by_cases hle : ‖w‖ ≤ 1
  · linarith [Finset.sum_nonneg (s := Finset.range p.natDegree) (fun k _ => norm_nonneg (p.coeff k))]
  · have hlt : 1 < ‖w‖ := lt_of_not_ge hle
    have hpos : 0 < ‖w‖ := by linarith
    have hev : w ^ p.natDegree + ∑ k ∈ Finset.range p.natDegree, p.coeff k * w ^ k = 0 := by
      have h1 : p.eval w = ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * w ^ k := by
        rw [Polynomial.eval_eq_sum_range]
      rw [Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_comm] at h1
      rw [← h1, hw]
    have hnorm : ‖w‖ ^ p.natDegree ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖w‖ ^ k := by
      have h2 : w ^ p.natDegree = -(∑ k ∈ Finset.range p.natDegree, p.coeff k * w ^ k) :=
        eq_neg_of_add_eq_zero_left hev
      calc ‖w‖ ^ p.natDegree = ‖w ^ p.natDegree‖ := (norm_pow w _).symm
        _ = ‖∑ k ∈ Finset.range p.natDegree, p.coeff k * w ^ k‖ := by rw [h2, norm_neg]
        _ ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k * w ^ k‖ := norm_sum_le _ _
        _ = ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖w‖ ^ k := by
            refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
    have hdeg : 1 ≤ p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
      rw [hd0] at hnorm
      simp at hnorm
      linarith
    have hpow : ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ * ‖w‖ ^ k ≤
        (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖w‖ ^ (p.natDegree - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_le : k ≤ p.natDegree - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlt.le hk_le) (norm_nonneg _)
    have hmul : ‖w‖ * ‖w‖ ^ (p.natDegree - 1) ≤
        (∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖) * ‖w‖ ^ (p.natDegree - 1) := by
      have hs : ‖w‖ * ‖w‖ ^ (p.natDegree - 1) = ‖w‖ ^ p.natDegree := by
        rw [← pow_succ', Nat.sub_add_cancel hdeg]
      linarith
    have hle2 : ‖w‖ ≤ ∑ k ∈ Finset.range p.natDegree, ‖p.coeff k‖ :=
      le_of_mul_le_mul_right hmul (pow_pos hpos _)
    linarith

lemma circleIntegral_mul_inv_sub (c r : ℂ) (R : ℝ) (hR : 0 < R) (hr : r ∉ Metric.sphere c R)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    (∮ w in C(c, R), f w * (w - r)⁻¹) =
      if r ∈ Metric.ball c R then 2 * Real.pi * Complex.I * f r else 0 := by
  have hdiv : (fun w => f w * (w - r)⁻¹) = (fun w => f w / (w - r)) := by
    ext w; rw [div_eq_mul_inv]
  rw [hdiv]
  by_cases hmem : r ∈ Metric.ball c R
  · simp only [hmem, ↓reduceIte]
    exact Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
      Set.countable_empty hmem hf.continuous.continuousOn
      (fun z _ => hf z)
  · simp only [hmem, ↓reduceIte]
    have hout : r ∉ Metric.closedBall c R := by
      intro hcl
      have hdist : dist r c ≤ R := Metric.mem_closedBall.mp hcl
      have hne : dist r c ≠ R := by
        intro heq; exact hr (Metric.mem_sphere.mpr heq)
      exact hmem (Metric.mem_ball.mpr (lt_of_le_of_ne hdist hne))
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
      Set.countable_empty ?_ ?_
    · refine hf.continuous.continuousOn.div (continuous_id.sub continuous_const).continuousOn ?_
      intro z hz h0
      exact hout (sub_eq_zero.mp h0 ▸ hz)
    · intro z hz
      have hne : z - r ≠ 0 := sub_ne_zero.mpr (fun h => hout (h ▸ Metric.ball_subset_closedBall hz.1))
      exact (hf z).div (differentiableAt_id.sub (differentiableAt_const r)) hne

lemma circleIntegral_logDeriv_monic_general (p : ℂ[X]) (hp : p.Monic)
    (c : ℂ) (R : ℝ) (hR : 0 < R) (hsp : ∀ w ∈ Metric.sphere c R, p.eval w ≠ 0)
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    (∮ w in C(c, R), f w * (p.derivative.eval w / p.eval w)) =
      2 * Real.pi * Complex.I *
        ((p.roots.filter (fun r => r ∈ Metric.ball c R)).map f).sum := by
  have hcongr : Set.EqOn (fun w => f w * (p.derivative.eval w / p.eval w))
      (fun w => (p.roots.map fun r => f w * (w - r)⁻¹).sum) (Metric.sphere c |R|) := by
    intro w hw
    rw [abs_of_pos hR] at hw
    dsimp only
    rw [eval_derivative_div_monic p hp w (hsp w hw)]
    induction p.roots using Multiset.induction_on with
    | empty => simp
    | cons r s ih => simp [mul_add, ih]
  rw [circleIntegral.integral_congr hR.le (by simpa [abs_of_pos hR] using hcongr)]
  have hr_not_sp : ∀ r ∈ p.roots, r ∉ Metric.sphere c R := by
    intro r hr hmem
    exact hsp r hmem (Polynomial.isRoot_of_mem_roots hr)
  have hint_term : ∀ r : ℂ, r ∉ Metric.sphere c R →
      CircleIntegrable (fun w => f w * (w - r)⁻¹) c R := by
    intro r hr
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine hf.continuous.continuousOn.mul ?_
    refine ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn ?_
    intro w hw h0
    rw [sub_eq_zero.mp h0] at hw
    exact hr hw
  have hint_ms : ∀ s : Multiset ℂ, (∀ r ∈ s, r ∉ Metric.sphere c R) →
      CircleIntegrable (fun w => (s.map fun r => f w * (w - r)⁻¹).sum) c R := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp [circleIntegrable_const]
    | cons x u ihu =>
      intro hxu
      have hx := hxu x (Multiset.mem_cons_self x u)
      have hu : ∀ y ∈ u, y ∉ Metric.sphere c R := fun y hy => hxu y (Multiset.mem_cons_of_mem hy)
      have hadd : (fun w => ((x ::ₘ u).map fun r => f w * (w - r)⁻¹).sum) =
          (fun w => f w * (w - x)⁻¹) + (fun w => (u.map fun r => f w * (w - r)⁻¹).sum) := by
        ext w; simp
      rw [hadd]
      exact (hint_term x hx).add (ihu hu)
  have hsum : ∀ s : Multiset ℂ, (∀ r ∈ s, r ∉ Metric.sphere c R) →
      (∮ w in C(c, R), (s.map fun r => f w * (w - r)⁻¹).sum) =
        2 * Real.pi * Complex.I * ((s.filter (fun r => r ∈ Metric.ball c R)).map f).sum := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp [circleIntegral]
    | cons r t ih =>
      have hr : r ∉ Metric.sphere c R := hs r (Multiset.mem_cons_self r t)
      have ht : ∀ x ∈ t, x ∉ Metric.sphere c R := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [circleIntegral.integral_add (hint_term r hr) (hint_ms t ht),
        circleIntegral_mul_inv_sub c r R hR hr f hf, ih ht]
      by_cases hmem : r ∈ Metric.ball c R
      · rw [Multiset.filter_cons_of_pos _ hmem, Multiset.map_cons, Multiset.sum_cons]
        simp only [hmem, ↓reduceIte]
        ring
      · rw [Multiset.filter_cons_of_neg _ hmem]
        simp only [hmem, ↓reduceIte, zero_add]
  exact hsum p.roots hr_not_sp

lemma circleIntegral_logDeriv_monic (p : ℂ[X]) (hp : p.Monic)
    (c : ℂ) (R : ℝ) (hR : 0 < R) (hsp : ∀ w ∈ Metric.sphere c R, p.eval w ≠ 0) :
    (∮ w in C(c, R), p.derivative.eval w / p.eval w) =
      2 * Real.pi * Complex.I *
        ((p.roots.filter (fun r => r ∈ Metric.ball c R)).card : ℂ) := by
  have h := circleIntegral_logDeriv_monic_general p hp c R hR hsp (fun _ => 1)
    (differentiable_const 1)
  simpa using h

lemma circleIntegral_mul_logDeriv_monic (p : ℂ[X]) (hp : p.Monic)
    (c : ℂ) (R : ℝ) (hR : 0 < R) (hsp : ∀ w ∈ Metric.sphere c R, p.eval w ≠ 0) :
    (∮ w in C(c, R), w * (p.derivative.eval w / p.eval w)) =
      2 * Real.pi * Complex.I *
        (p.roots.filter (fun r => r ∈ Metric.ball c R)).sum := by
  have h := circleIntegral_logDeriv_monic_general p hp c R hR hsp id differentiable_id
  simpa using h

private lemma continuousOn_intervalIntegral_of_continuousOn_prod {G : ℝ × ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hG : ContinuousOn G (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b)) :
    ContinuousOn (fun t : ℝ => ∫ θ in a..b, G (t, θ)) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨M_bd, hM_bd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG
  intro t₀ ht₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun _ => M_bd) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hcontθ : ContinuousOn (fun θ => G (t, θ)) (Set.Icc a b) :=
      hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => ⟨ht, hθ⟩)
    rw [Set.uIoc_of_le hab]
    exact (hcontθ.intervalIntegrable_of_Icc hab).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards with θ hθ
    rw [Set.uIoc_of_le hab] at hθ
    exact hM_bd (t, θ) ⟨ht, ⟨hθ.1.le, hθ.2⟩⟩
  · filter_upwards with θ hθ
    rw [Set.uIoc_of_le hab] at hθ
    have hθ' : θ ∈ Set.Icc a b := ⟨hθ.1.le, hθ.2⟩
    have hmap : ContinuousWithinAt (fun t : ℝ => (t, θ)) (Set.Icc (0 : ℝ) 1) t₀ :=
      continuousWithinAt_id.prodMk continuousWithinAt_const
    have hG_at : ContinuousWithinAt G (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) (t₀, θ) :=
      hG (t₀, θ) ⟨ht₀, hθ'⟩
    exact hG_at.comp (f := fun t : ℝ => (t, θ)) hmap (fun t ht => ⟨ht, hθ'⟩)

private lemma eq_of_continuousOn_Icc_nat {f : ℝ → ℂ} {g : ℝ → ℕ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = (g t : ℂ)) : f 1 = f 0 := by
  have hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) 1] t, f s = f t := by
    intro t ht
    have hclose : ∀ᶠ s in 𝓝[Set.Icc (0 : ℝ) 1] t, ‖f s - f t‖ < 1 := by
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp (hf t ht) 1 zero_lt_one
    filter_upwards [hclose, self_mem_nhdsWithin] with s hlt hs
    rw [hfg s hs, hfg t ht] at hlt ⊢
    have hab : g s = g t := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(g s : ℝ) - (g t : ℝ)| := by
        have : (1 : ℤ) ≤ |(g s : ℤ) - (g t : ℤ)| :=
          Int.one_le_abs (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
        exact_mod_cast this
      have hnorm : ‖((g s : ℂ) - (g t : ℂ))‖ = |(g s : ℝ) - (g t : ℝ)| := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      linarith
    rw [hab]
  have hlc : IsLocallyConstant (fun x : Set.Icc (0 : ℝ) 1 => f x.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have h1 := hloc x.1 x.2
    rw [eventually_nhdsWithin_iff] at h1
    rw [nhds_induced]
    exact Filter.eventually_comap.mpr (h1.mono fun y hy z hzy => by subst hzy; exact hy z.2)
  have hpre : IsPreconnected (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
    (Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))).isPreconnected_univ
  exact hlc.apply_eq_of_isPreconnected hpre
    (Set.mem_univ (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Set.Icc (0 : ℝ) 1))
    (Set.mem_univ (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Set.Icc (0 : ℝ) 1))

/-- Monic homotopy preserves root count inside a circle when `‖q - p‖ < ‖p‖` on the boundary. -/
lemma rouche_roots_card (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hdeg : p.natDegree = q.natDegree) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hbound : ∀ w ∈ Metric.sphere c R, ‖q.eval w - p.eval w‖ < ‖p.eval w‖) :
    (q.roots.filter (fun r => r ∈ Metric.ball c R)).card =
      (p.roots.filter (fun r => r ∈ Metric.ball c R)).card := by
  let pt (t : ℝ) : ℂ[X] := C (1 - (t : ℂ)) * p + C (t : ℂ) * q
  have hpt_monic : ∀ t : ℝ, (pt t).Monic := by
    intro t
    have hcoeff : ∀ k, (pt t).coeff k = (1 - (t : ℂ)) * p.coeff k + (t : ℂ) * q.coeff k := by
      intro k; simp only [pt, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hdeg_le : (pt t).natDegree ≤ p.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt hk,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hk)]
      ring
    have hlead : (pt t).coeff p.natDegree = 1 := by
      rw [hcoeff, hp.coeff_natDegree, hdeg, hq.coeff_natDegree]; ring
    have hdeg_eq : (pt t).natDegree = p.natDegree :=
      le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hlead]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hlead]
  have hpt_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Metric.sphere c R, (pt t).eval w ≠ 0 := by
    intro t ht w hw h0
    have hev : (pt t).eval w = p.eval w + (t : ℂ) * (q.eval w - p.eval w) := by
      simp only [pt, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; ring
    have hlt : ‖(t : ℂ) * (q.eval w - p.eval w)‖ < ‖p.eval w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖q.eval w - p.eval w‖ ≤ 1 * ‖q.eval w - p.eval w‖ :=
            mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖q.eval w - p.eval w‖ := one_mul _
        _ < ‖p.eval w‖ := hbound w hw
    have h1 : p.eval w = -((t : ℂ) * (q.eval w - p.eval w)) :=
      eq_neg_of_add_eq_zero_left (hev ▸ h0)
    have hge : ‖p.eval w‖ = ‖(t : ℂ) * (q.eval w - p.eval w)‖ := by
      conv_lhs => rw [h1]; exact norm_neg _
    linarith
  let N_fun (t : ℝ) : ℂ :=
    (2 * Real.pi * Complex.I)⁻¹ * (∮ w in C(c, R), (pt t).derivative.eval w / (pt t).eval w)
  have hN_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      N_fun t = (((pt t).roots.filter (fun r => r ∈ Metric.ball c R)).card : ℂ) := by
    intro t ht
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    simp only [N_fun]
    rw [circleIntegral_logDeriv_monic (pt t) (hpt_monic t) c R hR (hpt_ne t ht),
      inv_mul_cancel_left₀ h2pi]
  let G : ℝ × ℝ → ℂ := fun x =>
    (circleMap 0 R x.2 * Complex.I *
      ((1 - (x.1 : ℂ)) * p.derivative.eval (circleMap c R x.2) +
        (x.1 : ℂ) * q.derivative.eval (circleMap c R x.2))) /
    ((1 - (x.1 : ℂ)) * p.eval (circleMap c R x.2) + (x.1 : ℂ) * q.eval (circleMap c R x.2))
  have hpt_ev : ∀ t w, (pt t).eval w = (1 - (t : ℂ)) * p.eval w + (t : ℂ) * q.eval w := by
    intro t w; simp [pt]
  have hpt_dev : ∀ t w,
      (pt t).derivative.eval w = (1 - (t : ℂ)) * p.derivative.eval w + (t : ℂ) * q.derivative.eval w := by
    intro t w; simp [pt, Polynomial.derivative_add, Polynomial.derivative_mul]
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    have hcm0 : Continuous (fun x : ℝ × ℝ => circleMap 0 R x.2) :=
      (continuous_circleMap 0 R).comp continuous_snd
    have hcmc : Continuous (fun x : ℝ × ℝ => circleMap c R x.2) :=
      (continuous_circleMap c R).comp continuous_snd
    have ht1 : Continuous (fun x : ℝ × ℝ => (x.1 : ℂ)) :=
      Complex.continuous_ofReal.comp continuous_fst
    have hnum : Continuous (fun x : ℝ × ℝ =>
        circleMap 0 R x.2 * Complex.I *
          ((1 - (x.1 : ℂ)) * p.derivative.eval (circleMap c R x.2) +
            (x.1 : ℂ) * q.derivative.eval (circleMap c R x.2))) :=
      (hcm0.mul continuous_const).mul
        (((continuous_const.sub ht1).mul (p.derivative.continuous.comp hcmc)).add
          (ht1.mul (q.derivative.continuous.comp hcmc)))
    have hden : Continuous (fun x : ℝ × ℝ =>
        (1 - (x.1 : ℂ)) * p.eval (circleMap c R x.2) + (x.1 : ℂ) * q.eval (circleMap c R x.2)) :=
      ((continuous_const.sub ht1).mul (p.continuous.comp hcmc)).add
        (ht1.mul (q.continuous.comp hcmc))
    refine hnum.continuousOn.div hden.continuousOn fun x hx => ?_
    rw [← hpt_ev]
    exact hpt_ne x.1 hx.1 (circleMap c R x.2) (circleMap_mem_sphere c hR.le x.2)
  have hI_cont := continuousOn_intervalIntegral_of_continuousOn_prod (by positivity) hG_cont
  have hN_cont : ContinuousOn N_fun (Set.Icc (0 : ℝ) 1) := by
    have hN_eq_I : Set.EqOn N_fun
        (fun t => (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), G (t, θ))
        (Set.Icc (0 : ℝ) 1) := by
      intro t _
      simp only [N_fun, circleIntegral, deriv_circleMap, smul_eq_mul]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [G, hpt_ev, hpt_dev, mul_div_assoc]
    exact (continuousOn_const.mul hI_cont).congr hN_eq_I
  have hconst : N_fun 1 = N_fun 0 :=
    eq_of_continuousOn_Icc_nat hN_cont hN_eq
  rw [hN_eq 1 ⟨zero_le_one, le_rfl⟩, hN_eq 0 ⟨le_rfl, zero_le_one⟩] at hconst
  have hpt1 : pt 1 = q := by simp [pt]
  have hpt0 : pt 0 = p := by simp [pt]
  rw [hpt1, hpt0] at hconst
  exact_mod_cast hconst

/-- Continuity of monic polynomial roots: for small coefficient perturbation, roots stay
inside disjoint `ρ`-balls around the distinct roots of `p` with exact multiplicity preservation. -/
lemma roots_near_monic (p : ℂ[X]) (hp : p.Monic) (ρ : ℝ) (hρ : 0 < ρ)
    (hdisj : ∀ r₁ ∈ p.roots, ∀ r₂ ∈ p.roots, r₁ ≠ r₂ → 2 * ρ ≤ dist r₁ r₂) :
    ∃ δ > 0, ∀ q : ℂ[X], q.Monic → q.natDegree = p.natDegree →
      (∀ k < p.natDegree, ‖q.coeff k - p.coeff k‖ < δ) →
      (∀ r ∈ p.roots, (q.roots.filter (fun w => w ∈ Metric.ball r ρ)).card = p.roots.count r) ∧
      (∀ w ∈ q.roots, ∃ r ∈ p.roots, w ∈ Metric.ball r ρ) := by
  let S : Finset ℂ := p.roots.toFinset
  have hmin_each : ∀ r ∈ S, ∃ m > 0, ∀ w ∈ Metric.sphere r ρ, m ≤ ‖p.eval w‖ := by
    intro r hr
    have hsp_ne : ∀ w ∈ Metric.sphere r ρ, ‖p.eval w‖ ≠ 0 := by
      intro w hw h0
      have hroot : w ∈ p.roots := (Polynomial.mem_roots hp.ne_zero).mpr (norm_eq_zero.mp h0)
      have hdist : dist w r = ρ := Metric.mem_sphere.mp hw
      have hne : w ≠ r := fun h => by rw [h, dist_self] at hdist; linarith
      have h2 := hdisj w hroot r (Multiset.mem_toFinset.mp hr) hne
      linarith
    have hcomp : IsCompact (Metric.sphere r ρ) := isCompact_sphere r ρ
    have hne_sp : (Metric.sphere r ρ).Nonempty := NormedSpace.sphere_nonempty.mpr hρ.le
    obtain ⟨w₀, hw₀, hmin⟩ := hcomp.exists_isMinOn hne_sp (p.continuous.norm.continuousOn)
    have hpos : 0 < ‖p.eval w₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hsp_ne w₀ hw₀))
    exact ⟨‖p.eval w₀‖, hpos, fun w hw => hmin hw⟩
  let sup_r : NNReal := S.sup (fun r => ‖r‖₊)
  let Rmax : ℝ := 1 + ρ + (sup_r : ℝ)
  have hRmax_pos : 0 < Rmax := by positivity
  have hnorm_on_sp : ∀ r ∈ S, ∀ w ∈ Metric.sphere r ρ, ‖w‖ ≤ Rmax := by
    intro r hr w hw
    have h1 : ‖w - r‖ = ρ := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hw
    have h2 : ‖w‖ ≤ ‖r‖ + ρ := by
      calc ‖w‖ = ‖(w - r) + r‖ := by ring_nf
        _ ≤ ‖w - r‖ + ‖r‖ := norm_add_le _ _
        _ = ‖r‖ + ρ := by linarith
    have h3 : ‖r‖ ≤ (sup_r : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun x => ‖x‖₊) hr
    linarith
  choose m_fn hm_pos hm_le using hmin_each
  have hex_m0 : ∃ m₀ > 0, ∀ r (hr : r ∈ S), ∀ w ∈ Metric.sphere r ρ, m₀ ≤ ‖p.eval w‖ := by
    by_cases hS : S.Nonempty
    · let f : ℂ → ℝ := fun r => if hr : r ∈ S then m_fn r hr else 1
      obtain ⟨r₀, hr₀, hmin⟩ := S.exists_min_image f hS
      refine ⟨f r₀, by simp only [f, hr₀, ↓reduceDIte]; exact hm_pos r₀ hr₀, fun r hr w hw => ?_⟩
      have h1 : f r₀ ≤ f r := hmin r hr
      simp only [f, hr, ↓reduceDIte] at h1
      exact h1.trans (hm_le r hr w hw)
    · exact ⟨1, zero_lt_one, fun r hr => False.elim (hS ⟨r, hr⟩)⟩
  rcases hex_m0 with ⟨m₀, hm₀_pos, hm₀_le⟩
  let Cpow : ℝ := 1 + ∑ k ∈ Finset.range p.natDegree, Rmax ^ k
  have hCpow_pos : 0 < Cpow := by
    have : 0 ≤ ∑ k ∈ Finset.range p.natDegree, Rmax ^ k :=
      Finset.sum_nonneg fun k _ => pow_nonneg hRmax_pos.le k
    linarith
  refine ⟨m₀ / Cpow, div_pos hm₀_pos hCpow_pos, fun q hq hdeg hcoeff => ?_⟩
  have hcount : ∀ r ∈ p.roots,
      (q.roots.filter (fun w => w ∈ Metric.ball r ρ)).card = p.roots.count r := by
    intro r hr
    have hrS : r ∈ S := Multiset.mem_toFinset.mpr hr
    have hrouche : (q.roots.filter (fun w => w ∈ Metric.ball r ρ)).card =
        (p.roots.filter (fun w => w ∈ Metric.ball r ρ)).card := by
      refine rouche_roots_card p q hp hq hdeg.symm r ρ hρ fun w hw => ?_
      have hdiff : q.eval w - p.eval w =
          ∑ k ∈ Finset.range p.natDegree, (q.coeff k - p.coeff k) * w ^ k := by
        have hqev : q.eval w = (∑ k ∈ Finset.range p.natDegree, q.coeff k * w ^ k) + w ^ p.natDegree := by
          rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, ← hdeg, hq.coeff_natDegree,
            one_mul, hdeg]
        have hpev : p.eval w = (∑ k ∈ Finset.range p.natDegree, p.coeff k * w ^ k) + w ^ p.natDegree := by
          rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul]
        rw [hqev, hpev, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hnorm_diff : ‖q.eval w - p.eval w‖ < m₀ := by
        rw [hdiff]
        calc ‖∑ k ∈ Finset.range p.natDegree, (q.coeff k - p.coeff k) * w ^ k‖
            ≤ ∑ k ∈ Finset.range p.natDegree, ‖(q.coeff k - p.coeff k) * w ^ k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range p.natDegree, (m₀ / Cpow) * Rmax ^ k := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [norm_mul, norm_pow]
              have hk' := Finset.mem_range.mp hk
              exact mul_le_mul (hcoeff k hk').le
                (pow_le_pow_left₀ (norm_nonneg _) (hnorm_on_sp r hrS w hw) k)
                (pow_nonneg (norm_nonneg _) k) (div_pos hm₀_pos hCpow_pos).le
          _ = (m₀ / Cpow) * ∑ k ∈ Finset.range p.natDegree, Rmax ^ k := by rw [← Finset.mul_sum]
          _ < (m₀ / Cpow) * Cpow := by
              refine mul_lt_mul_of_pos_left ?_ (div_pos hm₀_pos hCpow_pos)
              simp only [Cpow]; linarith
          _ = m₀ := div_mul_cancel₀ m₀ hCpow_pos.ne'
      exact lt_of_lt_of_le hnorm_diff (hm₀_le r hrS w hw)
    rw [hrouche]
    have hfilt : p.roots.filter (fun w => w ∈ Metric.ball r ρ) =
        p.roots.filter (fun w => r = w) := by
      refine Multiset.filter_congr fun w hw => ?_
      constructor
      · intro hball
        by_contra hne
        have h1 : dist w r < ρ := Metric.mem_ball.mp hball
        have h2 := hdisj w hw r hr (Ne.symm hne)
        linarith
      · intro heq
        subst heq
        exact Metric.mem_ball_self hρ
    rw [hfilt, Multiset.count_eq_card_filter_eq]
  refine ⟨hcount, ?_⟩
  have hballs_disj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ ≠ r₂ →
      Disjoint (Metric.ball r₁ ρ) (Metric.ball r₂ ρ) := by
    intro r₁ h₁ r₂ h₂ hne
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have d1 : dist w r₁ < ρ := Metric.mem_ball.mp hw₁
    have d2 : dist w r₂ < ρ := Metric.mem_ball.mp hw₂
    have d12 := hdisj r₁ (Multiset.mem_toFinset.mp h₁) r₂ (Multiset.mem_toFinset.mp h₂) hne
    have htri := dist_triangle_left r₁ r₂ w
    linarith
  have hsum_card : ∀ t : Multiset ℂ,
      ∑ r ∈ S, (t.filter (fun w => w ∈ Metric.ball r ρ)).card =
      (t.filter (fun w => ∃ r ∈ S, w ∈ Metric.ball r ρ)).card := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons w t ih =>
      by_cases hex : ∃ r ∈ S, w ∈ Metric.ball r ρ
      · rcases hex with ⟨r₀, hr₀, hwr₀⟩
        have huniq : ∀ r ∈ S, w ∈ Metric.ball r ρ ↔ r = r₀ := by
          intro r hr
          constructor
          · intro hwr
            by_contra hne
            exact Set.disjoint_left.mp (hballs_disj r hr r₀ hr₀ hne) hwr hwr₀
          · rintro rfl; exact hwr₀
        have hstep : ∑ r ∈ S, ((w ::ₘ t).filter (fun x => x ∈ Metric.ball r ρ)).card =
            (∑ r ∈ S, (t.filter (fun x => x ∈ Metric.ball r ρ)).card) + 1 := by
          have h1 : ∀ r ∈ S, ((w ::ₘ t).filter (fun x => x ∈ Metric.ball r ρ)).card =
              (t.filter (fun x => x ∈ Metric.ball r ρ)).card + if r = r₀ then 1 else 0 := by
            intro r hr
            by_cases heq : r = r₀
            · subst heq
              rw [Multiset.filter_cons_of_pos _ hwr₀, Multiset.card_cons]; simp
            · have hnot : w ∉ Metric.ball r ρ := fun h => heq ((huniq r hr).mp h)
              rw [Multiset.filter_cons_of_neg _ hnot]; simp [heq]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq' S r₀]
          simp [hr₀]
        have hpos_ex : (fun x => ∃ r ∈ S, x ∈ Metric.ball r ρ) w := ⟨r₀, hr₀, hwr₀⟩
        rw [hstep, ih, Multiset.filter_cons_of_pos (p := fun x => ∃ r ∈ S, x ∈ Metric.ball r ρ) t hpos_ex,
          Multiset.card_cons]
      · have hstep : ∑ r ∈ S, ((w ::ₘ t).filter (fun x => x ∈ Metric.ball r ρ)).card =
            ∑ r ∈ S, (t.filter (fun x => x ∈ Metric.ball r ρ)).card := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hnot : w ∉ Metric.ball r ρ := fun h => hex ⟨r, hr, h⟩
          rw [Multiset.filter_cons_of_neg _ hnot]
        rw [hstep, ih, Multiset.filter_cons_of_neg (p := fun x => ∃ r ∈ S, x ∈ Metric.ball r ρ) t hex]
  have hcard_eq : (q.roots.filter (fun w => ∃ r ∈ S, w ∈ Metric.ball r ρ)).card = q.roots.card := by
    rw [← hsum_card q.roots]
    calc ∑ r ∈ S, (q.roots.filter (fun w => w ∈ Metric.ball r ρ)).card
        = ∑ r ∈ S, p.roots.count r :=
            Finset.sum_congr rfl fun r hr => hcount r (Multiset.mem_toFinset.mp hr)
      _ = p.roots.card := Multiset.toFinset_sum_count_eq p.roots
      _ = p.natDegree := monic_roots_card p
      _ = q.natDegree := hdeg.symm
      _ = q.roots.card := (monic_roots_card q).symm
  have hall_filt : q.roots.filter (fun w => ∃ r ∈ S, w ∈ Metric.ball r ρ) = q.roots :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hcard_eq.ge
  intro w hw
  rw [← hall_filt] at hw
  rcases (Multiset.mem_filter.mp hw).2 with ⟨r, hr, hball⟩
  exact ⟨r, Multiset.mem_toFinset.mp hr, hball⟩

/-- Existence of a separation radius `ρ > 0` for the distinct roots of a polynomial. -/
lemma exists_root_sep_radius (p : ℂ[X]) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > 0, ρ ≤ ε ∧
      ∀ r₁ ∈ p.roots, ∀ r₂ ∈ p.roots, r₁ ≠ r₂ → 2 * ρ ≤ dist r₁ r₂ := by
  let S : Finset ℂ := p.roots.toFinset
  let pairs : Finset (ℂ × ℂ) := (S ×ˢ S).filter (fun x => x.1 ≠ x.2)
  by_cases hp : pairs.Nonempty
  · obtain ⟨⟨r₁, r₂⟩, hmem, hmin⟩ := pairs.exists_min_image (fun x => dist x.1 x.2) hp
    have hne : r₁ ≠ r₂ := (Finset.mem_filter.mp hmem).2
    have hpos : 0 < dist r₁ r₂ := dist_pos.mpr hne
    refine ⟨min ε (dist r₁ r₂ / 2), lt_min hε (half_pos hpos), min_le_left _ _, ?_⟩
    intro x hx y hy hxy
    have hxy_mem : (x, y) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Multiset.mem_toFinset.mpr hx, Multiset.mem_toFinset.mpr hy⟩, hxy⟩
    have hle : dist r₁ r₂ ≤ dist x y := hmin (x, y) hxy_mem
    have h2 : min ε (dist r₁ r₂ / 2) ≤ dist r₁ r₂ / 2 := min_le_right _ _
    linarith
  · refine ⟨ε, hε, le_rfl, fun x hx y hy hxy => False.elim ?_⟩
    exact hp ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Multiset.mem_toFinset.mpr hx, Multiset.mem_toFinset.mpr hy⟩, hxy⟩⟩

/-! ### Section 3a: Spectral Function M(z), Non-Real Eigenvalues, and Holomorphicity -/

/-- Resolvent product `S * (z I - diag(a))⁻¹` for diagonal `a` and Hermitian `S`. -/
def resProd {d : ℕ} (a_vec : Fin d → ℝ) (S : Mat d) (z : ℂ) : Mat d :=
  S * Matrix.diagonal (fun i => (z - (a_vec i : ℂ))⁻¹)

/-- Sum of eigenvalues of `S * (z I - diag(a))⁻¹` in the open lower half-plane. -/
def lowerEigSum {d : ℕ} (a_vec : Fin d → ℝ) (S : Mat d) (z : ℂ) : ℂ :=
  ((resProd a_vec S z).charpoly.roots.filter (fun w => w.im < 0)).sum

/-- Real planar pinching density for diagonal `a_vec` and Hermitian `B`. -/
def diagDensity {d : ℕ} (a_vec : Fin d → ℝ) (B : Mat d) (a b : ℝ) : ℝ :=
  if ∀ i : Fin d, a ≠ a_vec i then
    (1 / (2 * Real.pi)) *
      ((resProd a_vec (B - (b : ℂ) • (1 : Mat d)) (a : ℂ)).charpoly.roots.map
        (fun w => |w.im|)).sum
  else 0

lemma diagDensity_nonneg {d : ℕ} (a_vec : Fin d → ℝ) (B : Mat d) (a b : ℝ) :
    0 ≤ diagDensity a_vec B a b := by
  unfold diagDensity
  split_ifs
  · refine mul_nonneg (by positivity) ?_
    exact Multiset.sum_nonneg fun x hx => by
      rcases Multiset.mem_map.mp hx with ⟨w, _, rfl⟩
      exact abs_nonneg _
  · exact le_rfl

private lemma coeff_mul_range (p q : ℂ[X]) (m : ℕ) :
    (p * q).coeff m = ∑ k ∈ Finset.range (m + 1), p.coeff k * q.coeff (m - k) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]

private lemma coeff_sign_smul {n : Type*} (σ : Equiv.Perm n) [Fintype n] [DecidableEq n] (p : ℂ[X]) (k : ℕ) :
    (Equiv.Perm.sign σ • p).coeff k = ((Equiv.Perm.sign σ : ℤ) : ℂ) * p.coeff k := by
  rw [Units.smul_def]
  change Polynomial.lcoeff ℂ k ((Equiv.Perm.sign σ : ℤ) • p) = _
  rw [map_zsmul, Polynomial.lcoeff_apply, zsmul_eq_mul]

/-- Entries of `M.charpoly` depend continuously on `M`. -/
lemma continuous_charpoly_coeff {n : Type*} [Fintype n] [DecidableEq n] (k : ℕ) :
    Continuous (fun M : Matrix n n ℂ => M.charpoly.coeff k) := by
  have h1 : ∀ M : Matrix n n ℂ,
      M.charpoly.coeff k =
        ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (∏ i : n, (Matrix.charmatrix M (σ i) i)).coeff k := by
    intro M
    rw [Matrix.charpoly, Matrix.det_apply]
    change Polynomial.lcoeff ℂ k _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact coeff_sign_smul σ _ k
  have hprod_cont : ∀ (s : Finset n) (f : n → Matrix n n ℂ → ℂ[X]),
      (∀ i ∈ s, ∀ m, Continuous (fun M => (f i M).coeff m)) →
      ∀ m, Continuous (fun M => (∏ i ∈ s, f i M).coeff m) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => intro m; simp only [Finset.prod_empty]; exact continuous_const
    | insert a s ha ih =>
      intro m
      have hfs : ∀ i ∈ s, ∀ m', Continuous (fun M => (f i M).coeff m') :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hrew : (fun M => (∏ i ∈ insert a s, f i M).coeff m) =
          fun M => ∑ j ∈ Finset.range (m + 1), (f a M).coeff j * (∏ i ∈ s, f i M).coeff (m - j) := by
        ext M; rw [Finset.prod_insert ha, coeff_mul_range]
      rw [hrew]
      refine cont_sum _ _ fun j _ => ?_
      exact (hf a (Finset.mem_insert_self a s) j).mul (ih hfs (m - j))
  have hchar_entry : ∀ i j : n, ∀ m, Continuous (fun M : Matrix n n ℂ => (Matrix.charmatrix M i j).coeff m) := by
    intro i j m
    by_cases hij : i = j
    · subst hij
      have hrew : (fun M : Matrix n n ℂ => (Matrix.charmatrix M i i).coeff m) =
          fun M => (X : ℂ[X]).coeff m - (C (M i i)).coeff m := by
        ext M; simp [Matrix.charmatrix]
      rw [hrew]
      refine continuous_const.sub ?_
      by_cases hm : m = 0
      · subst hm; simp only [Polynomial.coeff_C_zero]
        exact (continuous_apply i).comp (continuous_apply i)
      · simp only [Polynomial.coeff_C, hm, ↓reduceIte]; exact continuous_const
    · have hrew : (fun M : Matrix n n ℂ => (Matrix.charmatrix M i j).coeff m) =
          fun M => -(C (M i j)).coeff m := by
        ext M; simp [Matrix.charmatrix, hij]
      rw [hrew]
      refine Continuous.neg ?_
      by_cases hm : m = 0
      · subst hm; simp only [Polynomial.coeff_C_zero]
        exact (continuous_apply j).comp (continuous_apply i)
      · simp only [Polynomial.coeff_C, hm, ↓reduceIte]; exact continuous_const
  simp_rw [h1]
  refine cont_sum _ _ fun σ _ => continuous_const.mul ?_
  exact hprod_cont Finset.univ (fun i M => Matrix.charmatrix M (σ i) i)
    (fun i _ m => hchar_entry (σ i) i m) k

/-- Entries of `M.charpoly` are differentiable in `z` whenever entries of `M z` are. -/
lemma differentiableAt_charpoly_coeff {n : Type*} [Fintype n] [DecidableEq n]
    (M : ℂ → Matrix n n ℂ) (z₀ : ℂ) (hM : ∀ i j, DifferentiableAt ℂ (fun z => M z i j) z₀)
    (k : ℕ) : DifferentiableAt ℂ (fun z => (M z).charpoly.coeff k) z₀ := by
  have h1 : ∀ z : ℂ,
      (M z).charpoly.coeff k =
        ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (∏ i : n, (Matrix.charmatrix (M z) (σ i) i)).coeff k := by
    intro z
    rw [Matrix.charpoly, Matrix.det_apply]
    change Polynomial.lcoeff ℂ k _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact coeff_sign_smul σ _ k
  have hprod_diff : ∀ (s : Finset n) (f : n → ℂ → ℂ[X]),
      (∀ i ∈ s, ∀ m, DifferentiableAt ℂ (fun z => (f i z).coeff m) z₀) →
      ∀ m, DifferentiableAt ℂ (fun z => (∏ i ∈ s, f i z).coeff m) z₀ := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => intro m; simp only [Finset.prod_empty]; exact differentiableAt_const _
    | insert a s ha ih =>
      intro m
      have hfs : ∀ i ∈ s, ∀ m', DifferentiableAt ℂ (fun z => (f i z).coeff m') z₀ :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hrew : (fun z => (∏ i ∈ insert a s, f i z).coeff m) =
          fun z => ∑ j ∈ Finset.range (m + 1), (f a z).coeff j * (∏ i ∈ s, f i z).coeff (m - j) := by
        ext z; rw [Finset.prod_insert ha, coeff_mul_range]
      rw [hrew]
      refine DifferentiableAt.fun_sum fun j _ => ?_
      exact (hf a (Finset.mem_insert_self a s) j).mul (ih hfs (m - j))
  have hchar_entry : ∀ i j : n, ∀ m,
      DifferentiableAt ℂ (fun z => (Matrix.charmatrix (M z) i j).coeff m) z₀ := by
    intro i j m
    by_cases hij : i = j
    · subst hij
      have hrew : (fun z => (Matrix.charmatrix (M z) i i).coeff m) =
          fun z => (X : ℂ[X]).coeff m - (C (M z i i)).coeff m := by
        ext z; simp [Matrix.charmatrix]
      rw [hrew]
      refine (differentiableAt_const _).sub ?_
      by_cases hm : m = 0
      · subst hm; simp only [Polynomial.coeff_C_zero]; exact hM i i
      · simp only [Polynomial.coeff_C, hm, ↓reduceIte]; exact differentiableAt_const _
    · have hrew : (fun z => (Matrix.charmatrix (M z) i j).coeff m) =
          fun z => -(C (M z i j)).coeff m := by
        ext z; simp [Matrix.charmatrix, hij]
      rw [hrew]
      refine DifferentiableAt.neg ?_
      by_cases hm : m = 0
      · subst hm; simp only [Polynomial.coeff_C_zero]; exact hM i j
      · simp only [Polynomial.coeff_C, hm, ↓reduceIte]; exact differentiableAt_const _
  simp_rw [h1]
  refine DifferentiableAt.fun_sum fun σ _ => (differentiableAt_const _).mul ?_
  exact hprod_diff Finset.univ (fun i z => Matrix.charmatrix (M z) (σ i) i)
    (fun i _ m => hchar_entry (σ i) i m) k

/-- Reduced block matrix on the nonzero eigenspace of `S`, removing the constant zero eigenvalues. -/
def redResProd {d : ℕ} (a_vec : Fin d → ℝ) {S : Mat d} (hS : S.IsHermitian) (z : ℂ) :
    Matrix {i : Fin d // hS.eigenvalues i ≠ 0} {i : Fin d // hS.eigenvalues i ≠ 0} ℂ :=
  let U := hS.eigenvectorUnitary
  let R' := star U.val * Matrix.diagonal (fun k => (z - (a_vec k : ℂ))⁻¹) * U.val
  Matrix.of fun i j => (hS.eigenvalues i.1 : ℂ) * R' i.1 j.1

lemma charpoly_resProd_eq_red {d : ℕ} (a_vec : Fin d → ℝ) {S : Mat d} (hS : S.IsHermitian)
    (z : ℂ) :
    (resProd a_vec S z).charpoly =
      (redResProd a_vec hS z).charpoly *
        X ^ Fintype.card {i : Fin d // ¬ hS.eigenvalues i ≠ 0} := by
  set U := hS.eigenvectorUnitary
  set D_res : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun k => (z - (a_vec k : ℂ))⁻¹)
  set D_S : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun k => (hS.eigenvalues k : ℂ))
  have hS_spec : S = U.val * D_S * star U.val := by
    simpa [U, D_S, Unitary.conjStarAlgAut_apply, Function.comp_def] using hS.spectral_theorem
  have hcp1 : (resProd a_vec S z).charpoly = (D_S * (star U.val * D_res * U.val)).charpoly := by
    unfold resProd
    conv_lhs => rw [hS_spec]
    calc (U.val * D_S * star U.val * D_res).charpoly
        = (U.val * (D_S * (star U.val * D_res))).charpoly := by simp only [Matrix.mul_assoc]
      _ = (D_S * (star U.val * D_res) * U.val).charpoly := Matrix.charpoly_mul_comm _ _
      _ = (D_S * (star U.val * D_res * U.val)).charpoly := by simp only [Matrix.mul_assoc]
  rw [hcp1]
  let e : {i : Fin d // hS.eigenvalues i ≠ 0} ⊕ {i : Fin d // ¬ hS.eigenvalues i ≠ 0} ≃ Fin d :=
    Equiv.sumCompl (fun i : Fin d => hS.eigenvalues i ≠ 0)
  let M : Matrix (Fin d) (Fin d) ℂ := D_S * (star U.val * D_res * U.val)
  rw [← Matrix.charpoly_reindex e.symm M]
  have hblock : M.reindex e.symm e.symm =
      Matrix.fromBlocks (redResProd a_vec hS z)
        (Matrix.of fun i j => M i.1 j.1) 0 0 := by
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, redResProd, Matrix.of_apply, M, D_S, D_res, U, e,
        Equiv.sumCompl_apply_inl, Matrix.diagonal_mul]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply, e, Equiv.sumCompl_apply_inl,
        Equiv.sumCompl_apply_inr]
    · have hi0 : hS.eigenvalues i.1 = 0 := not_not.mp i.2
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, M, D_S, e, Equiv.sumCompl_apply_inr,
        Equiv.sumCompl_apply_inl, Matrix.diagonal_mul, hi0, Complex.ofReal_zero, zero_mul]
    · have hi0 : hS.eigenvalues i.1 = 0 := not_not.mp i.2
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, M, D_S, e, Equiv.sumCompl_apply_inr,
        Matrix.diagonal_mul, hi0, Complex.ofReal_zero, zero_mul]
  rw [hblock, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero]

lemma lowerEigSum_eq_red {d : ℕ} (a_vec : Fin d → ℝ) {S : Mat d} (hS : S.IsHermitian) (z : ℂ) :
    lowerEigSum a_vec S z =
      ((redResProd a_vec hS z).charpoly.roots.filter (fun w => w.im < 0)).sum := by
  unfold lowerEigSum
  rw [charpoly_resProd_eq_red a_vec hS z]
  have hne1 : (redResProd a_vec hS z).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hne2 : (X : ℂ[X]) ^ Fintype.card {i : Fin d // ¬ hS.eigenvalues i ≠ 0} ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero hne1 hne2), Multiset.filter_add, Multiset.sum_add]
  have h0 : (((X : ℂ[X]) ^ Fintype.card {i : Fin d // ¬ hS.eigenvalues i ≠ 0}).roots.filter
      (fun w => w.im < 0)).sum = 0 := by
    rw [Polynomial.roots_pow, Polynomial.roots_X, Multiset.filter_nsmul]
    have hfilt0 : Multiset.filter (fun w : ℂ => w.im < 0) {(0 : ℂ)} = 0 := by
      rw [Multiset.filter_singleton]; simp
    rw [hfilt0, smul_zero, Multiset.sum_zero]
  rw [h0, add_zero]

/-- For `Im z > 0`, the reduced block `redResProd` has NO real eigenvalues (including `0`). -/
lemma redResProd_no_real_eigenvalue {d : ℕ} (a_vec : Fin d → ℝ) {S : Mat d} (hS : S.IsHermitian)
    {z : ℂ} (hz : 0 < z.im) (r : ℝ) :
    (redResProd a_vec hS z).charpoly.eval (r : ℂ) ≠ 0 := by
  intro hev
  rw [Matrix.eval_charpoly] at hev
  obtain ⟨u, hu_ne, hu_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hev
  have heig : redResProd a_vec hS z *ᵥ u = (r : ℂ) • u := by
    have hsub : (r : ℂ) • u - redResProd a_vec hS z *ᵥ u = 0 := by
      simpa [Matrix.sub_mulVec] using hu_eq
    exact (sub_eq_zero.mp hsub).symm
  set U := hS.eigenvectorUnitary
  set R' : Matrix (Fin d) (Fin d) ℂ :=
    star U.val * Matrix.diagonal (fun k => (z - (a_vec k : ℂ))⁻¹) * U.val
  let u_ext : Fin d → ℂ := fun k => if hk : hS.eigenvalues k ≠ 0 then u ⟨k, hk⟩ else 0
  have hu_ext_ne : u_ext ≠ 0 := by
    intro h0
    apply hu_ne
    ext i
    have h1 := congrFun h0 i.1
    simpa [u_ext, i.2] using h1
  let w : Fin d → ℂ := U.val *ᵥ u_ext
  have hw_ne : w ≠ 0 := by
    intro h0
    apply hu_ext_ne
    calc u_ext = (star U.val * U.val) *ᵥ u_ext := by
            rw [Unitary.coe_star_mul_self U, Matrix.one_mulVec]
      _ = star U.val *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have hLHS : ∑ i : {k : Fin d // hS.eigenvalues k ≠ 0},
      starRingEnd ℂ (u i) * ((hS.eigenvalues i.1 : ℂ)⁻¹ * (redResProd a_vec hS z *ᵥ u) i) =
      ∑ k : Fin d, ((‖w k‖ ^ 2 : ℝ) : ℂ) * (z - (a_vec k : ℂ))⁻¹ := by
    have hstep1 : ∀ i : {k : Fin d // hS.eigenvalues k ≠ 0},
        (hS.eigenvalues i.1 : ℂ)⁻¹ * (redResProd a_vec hS z *ᵥ u) i =
        ∑ j : {k : Fin d // hS.eigenvalues k ≠ 0}, R' i.1 j.1 * u j := by
      intro i
      simp only [Matrix.mulVec, dotProduct, redResProd, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hne : (hS.eigenvalues i.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr i.2
      calc (hS.eigenvalues i.1 : ℂ)⁻¹ * ((hS.eigenvalues i.1 : ℂ) * R' i.1 j.1 * u j)
          = ((hS.eigenvalues i.1 : ℂ)⁻¹ * (hS.eigenvalues i.1 : ℂ)) * (R' i.1 j.1 * u j) := by ring
        _ = R' i.1 j.1 * u j := by rw [inv_mul_cancel₀ hne, one_mul]
    simp_rw [hstep1]
    have hstep2 : ∑ i : {k : Fin d // hS.eigenvalues k ≠ 0},
        starRingEnd ℂ (u i) * ∑ j : {k : Fin d // hS.eigenvalues k ≠ 0}, R' i.1 j.1 * u j =
        star u_ext ⬝ᵥ R' *ᵥ u_ext := by
      have hinner : ∀ k : Fin d,
          ∑ j : {l : Fin d // hS.eigenvalues l ≠ 0}, R' k j.1 * u j =
            ∑ l : Fin d, R' k l * u_ext l := by
        intro k
        have heq : ∑ j : {l : Fin d // hS.eigenvalues l ≠ 0}, R' k j.1 * u j =
            ∑ j : {l : Fin d // hS.eigenvalues l ≠ 0}, R' k j.1 * u_ext j.1 :=
          Finset.sum_congr rfl fun j _ => by simp [u_ext, j.2]
        have hsub : ∑ j : {l : Fin d // hS.eigenvalues l ≠ 0}, R' k j.1 * u_ext j.1 =
            ∑ l : Fin d, if hS.eigenvalues l ≠ 0 then R' k l * u_ext l else 0 :=
          sum_subtype_pred (fun l => hS.eigenvalues l ≠ 0) (fun l => R' k l * u_ext l)
        exact (heq.trans hsub).trans (Finset.sum_congr rfl fun l _ => by
          by_cases hl : hS.eigenvalues l ≠ 0 <;> simp [u_ext, hl])
      simp_rw [hinner]
      have houter : ∑ i : {k : Fin d // hS.eigenvalues k ≠ 0},
          starRingEnd ℂ (u i) * ∑ l : Fin d, R' i.1 l * u_ext l =
          ∑ i : {k : Fin d // hS.eigenvalues k ≠ 0},
            starRingEnd ℂ (u_ext i.1) * ∑ l : Fin d, R' i.1 l * u_ext l :=
        Finset.sum_congr rfl fun i _ => by simp [u_ext, i.2]
      have hsub_out : ∑ i : {k : Fin d // hS.eigenvalues k ≠ 0},
          starRingEnd ℂ (u_ext i.1) * ∑ l : Fin d, R' i.1 l * u_ext l =
          ∑ k : Fin d, if hS.eigenvalues k ≠ 0 then
            starRingEnd ℂ (u_ext k) * ∑ l : Fin d, R' k l * u_ext l else 0 :=
        sum_subtype_pred (fun k => hS.eigenvalues k ≠ 0)
          (fun k => starRingEnd ℂ (u_ext k) * ∑ l : Fin d, R' k l * u_ext l)
      rw [houter, hsub_out]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun k _ => by
        by_cases hk : hS.eigenvalues k ≠ 0 <;> simp [u_ext, hk]
    rw [hstep2]
    have hstep3 : star u_ext ⬝ᵥ R' *ᵥ u_ext =
        star w ⬝ᵥ Matrix.diagonal (fun k => (z - (a_vec k : ℂ))⁻¹) *ᵥ w := by
      have hR'_eq : R' = star U.val * Matrix.diagonal (fun k => (z - (a_vec k : ℂ))⁻¹) * star (star U.val) := by
        simp [R', star_star]
      conv_lhs => rw [hR'_eq]
      have h := dot_mul_diag_mul_star (star U.val) (fun k => (z - (a_vec k : ℂ))⁻¹) u_ext
      simpa [w, star_star] using h
    rw [hstep3]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hc : starRingEnd ℂ (w k) * ((z - (a_vec k : ℂ))⁻¹ * w k) =
        (w k * starRingEnd ℂ (w k)) * (z - (a_vec k : ℂ))⁻¹ := by ring
    rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hRHS_im : (∑ i : {k : Fin d // hS.eigenvalues k ≠ 0},
      starRingEnd ℂ (u i) * ((hS.eigenvalues i.1 : ℂ)⁻¹ * (redResProd a_vec hS z *ᵥ u) i)).im = 0 := by
    rw [heig, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    have hrew : starRingEnd ℂ (u i) * ((hS.eigenvalues i.1 : ℂ)⁻¹ * ((r : ℂ) * u i)) =
        (((r : ℝ) * (hS.eigenvalues i.1)⁻¹ * ‖u i‖ ^ 2 : ℝ) : ℂ) := by
      have hc : u i * starRingEnd ℂ (u i) = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Complex.ofReal_mul, Complex.ofReal_inv]
      calc starRingEnd ℂ (u i) * ((hS.eigenvalues i.1 : ℂ)⁻¹ * ((r : ℂ) * u i))
          = (r : ℂ) * (hS.eigenvalues i.1 : ℂ)⁻¹ * (u i * starRingEnd ℂ (u i)) := by ring
        _ = (r : ℂ) * (hS.eigenvalues i.1 : ℂ)⁻¹ * ((‖u i‖ ^ 2 : ℝ) : ℂ) := by rw [hc]
    rw [hrew, Complex.ofReal_im]
  have hLHS_im_neg : (∑ k : Fin d, ((‖w k‖ ^ 2 : ℝ) : ℂ) * (z - (a_vec k : ℂ))⁻¹).im < 0 := by
    rw [Complex.im_sum]
    have hle : ∀ k : Fin d, (((‖w k‖ ^ 2 : ℝ) : ℂ) * (z - (a_vec k : ℂ))⁻¹).im ≤ 0 := by
      intro k
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.inv_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
      have hden : 0 < Complex.normSq (z - (a_vec k : ℂ)) :=
        Complex.normSq_pos.mpr (fun h => by
          have := congrArg Complex.im h; simp at this; linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin d, w k₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw_ne (funext hall)
    have hlt : (((‖w k₀‖ ^ 2 : ℝ) : ℂ) * (z - (a_vec k₀ : ℂ))⁻¹).im < 0 := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.inv_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
      have hden : 0 < Complex.normSq (z - (a_vec k₀ : ℂ)) :=
        Complex.normSq_pos.mpr (fun h => by
          have := congrArg Complex.im h; simp at this; linarith)
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr hk₀))
        (div_neg_of_neg_of_pos (by linarith) hden)
    simpa using Finset.sum_lt_sum (fun k _ => hle k) ⟨k₀, Finset.mem_univ k₀, hlt⟩
  rw [hLHS] at hRHS_im
  linarith

private lemma redResProd_entry_eq {d : ℕ} (a_vec : Fin d → ℝ) {S : Mat d} (hS : S.IsHermitian)
    (z : ℂ) (i j : {k : Fin d // hS.eigenvalues k ≠ 0}) :
    redResProd a_vec hS z i j =
      (hS.eigenvalues i.1 : ℂ) *
        ∑ k : Fin d,
          ((star hS.eigenvectorUnitary.val) i.1 k * hS.eigenvectorUnitary.val k j.1) *
            (z - (a_vec k : ℂ))⁻¹ := by
  simp only [redResProd, Matrix.of_apply]
  congr 1
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal]
  ring

private lemma redResProd_continuousOn {d : ℕ} (a_vec : Fin d → ℝ) {S : Mat d} (hS : S.IsHermitian)
    {K : Set ℂ} (hK : ∀ z ∈ K, 0 < z.im) :
    ContinuousOn (fun z => redResProd a_vec hS z) K := by
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  have hrew : (fun z => redResProd a_vec hS z i j) = fun z =>
      (hS.eigenvalues i.1 : ℂ) *
        ∑ k : Fin d,
          ((star hS.eigenvectorUnitary.val) i.1 k * hS.eigenvectorUnitary.val k j.1) *
            (z - (a_vec k : ℂ))⁻¹ := funext fun z => redResProd_entry_eq a_vec hS z i j
  rw [hrew]
  refine continuousOn_const.mul (contOn_sum Finset.univ _ fun k _ => continuousOn_const.mul ?_)
  refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz h0 => ?_
  have him := congrArg Complex.im h0; simp at him; linarith [hK z hz]

private lemma redResProd_differentiableAt {d : ℕ} (a_vec : Fin d → ℝ) {S : Mat d}
    (hS : S.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (i j : {k : Fin d // hS.eigenvalues k ≠ 0}) :
    DifferentiableAt ℂ (fun ζ => redResProd a_vec hS ζ i j) z := by
  have hrew : (fun ζ => redResProd a_vec hS ζ i j) = fun ζ =>
      (hS.eigenvalues i.1 : ℂ) *
        ∑ k : Fin d,
          ((star hS.eigenvectorUnitary.val) i.1 k * hS.eigenvectorUnitary.val k j.1) *
            (ζ - (a_vec k : ℂ))⁻¹ := funext fun ζ => redResProd_entry_eq a_vec hS ζ i j
  rw [hrew]
  refine (differentiableAt_const _).mul (DifferentiableAt.fun_sum fun k _ => ?_)
  have hne : z - (a_vec k : ℂ) ≠ 0 := fun h0 => by
    have him := congrArg Complex.im h0; simp at him; linarith
  exact (differentiableAt_const _).mul
    ((differentiableAt_id.sub (differentiableAt_const (a_vec k : ℂ))).inv hne)

private lemma exists_real_axis_strip {P_eval : ℂ × ℂ → ℂ} {z₀ : ℂ} {δ M_rad : ℝ}
    (hδ : 0 < δ) (hM_rad_pos : 0 < M_rad)
    (hP_cont : ContinuousOn P_eval (Metric.closedBall z₀ δ ×ˢ Set.univ))
    (hP_noreal : ∀ z ∈ Metric.closedBall z₀ δ, ∀ x : ℝ, P_eval (z, (x : ℂ)) ≠ 0) :
    ∃ ε > 0, ∀ z ∈ Metric.closedBall z₀ δ, ∀ w : ℂ,
      |w.re| ≤ M_rad → |w.im| ≤ ε → P_eval (z, w) ≠ 0 := by
  let Kz : Set ℂ := Metric.closedBall z₀ δ
  have hKz_comp : IsCompact Kz := isCompact_closedBall z₀ δ
  let K_real : Set (ℂ × ℂ) := Kz ×ˢ ((fun x : ℝ => (x : ℂ)) '' Set.Icc (-M_rad) M_rad)
  have hK_real_comp : IsCompact K_real :=
    hKz_comp.prod (isCompact_Icc.image Complex.continuous_ofReal)
  have hP_ne_real : ∀ p ∈ K_real, P_eval p ≠ 0 := by
    rintro ⟨z, w⟩ ⟨hz, x, _, rfl⟩; exact hP_noreal z hz x
  let K_big : Set (ℂ × ℂ) := Kz ×ˢ Metric.closedBall 0 (2 * M_rad)
  have hK_big_comp : IsCompact K_big := hKz_comp.prod (isCompact_closedBall 0 (2 * M_rad))
  have hK_real_sub : K_real ⊆ K_big := by
    rintro ⟨z, w⟩ ⟨hz, x, hx, rfl⟩
    refine ⟨hz, Metric.mem_closedBall.mpr ?_⟩
    simp only [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    linarith [abs_le.mpr hx]
  have hK_real_ne : K_real.Nonempty :=
    ⟨(z₀, 0), Metric.mem_closedBall_self hδ.le, 0, ⟨by linarith, by linarith⟩, by simp⟩
  obtain ⟨p₀, hp₀, hmin⟩ :=
    hK_real_comp.exists_isMinOn hK_real_ne (hP_cont.norm.mono (fun p hp => ⟨hp.1, trivial⟩))
  have hm_pos : 0 < ‖P_eval p₀‖ := norm_pos_iff.mpr (hP_ne_real p₀ hp₀)
  have huc : UniformContinuousOn P_eval K_big :=
    hK_big_comp.uniformContinuousOn_of_continuous (hP_cont.mono (fun p hp => ⟨hp.1, trivial⟩))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := huc (‖P_eval p₀‖ / 2) (half_pos hm_pos)
  refine ⟨min (M_rad / 2) (δ₁ / 2), lt_min (half_pos hM_rad_pos) (half_pos hδ₁_pos), ?_⟩
  intro z hz w hre him h0
  have hw_big : (z, w) ∈ K_big := by
    refine ⟨hz, Metric.mem_closedBall.mpr ?_⟩
    simp only [dist_zero_right]
    have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
    have h2 : |w.im| ≤ M_rad / 2 := him.trans (min_le_left _ _)
    linarith
  have hwr_mem : (z, (w.re : ℂ)) ∈ K_real := ⟨hz, w.re, abs_le.mp hre, rfl⟩
  have hdist_lt : dist (z, w) (z, (w.re : ℂ)) < δ₁ := by
    have hd : dist (z, w) (z, (w.re : ℂ)) = |w.im| := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      have hsub : w - (w.re : ℂ) = (w.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |w.im| ≤ δ₁ / 2 := him.trans (min_le_right _ _)
    linarith
  have hdiff : dist (P_eval (z, w)) (P_eval (z, (w.re : ℂ))) < ‖P_eval p₀‖ / 2 :=
    hδ₁ (z, w) hw_big (z, (w.re : ℂ)) (hK_real_sub hwr_mem) hdist_lt
  have hge : ‖P_eval p₀‖ ≤ ‖P_eval (z, (w.re : ℂ))‖ := hmin hwr_mem
  rw [h0, dist_zero_left] at hdiff
  linarith

/-- Generic fixed-circle representation for a continuous family of monic polynomials with no real roots. -/
private lemma exists_lower_circle_poly (r_deg : ℕ) (P : ℂ → ℂ[X])
    {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hP_monic : ∀ z ∈ Metric.closedBall z₀ δ, (P z).Monic)
    (hP_deg : ∀ z ∈ Metric.closedBall z₀ δ, (P z).natDegree = r_deg)
    (hcoeff_cont : ∀ k, ContinuousOn (fun z => (P z).coeff k) (Metric.closedBall z₀ δ))
    (hP_noreal : ∀ z ∈ Metric.closedBall z₀ δ, ∀ r : ℝ, (P z).eval (r : ℂ) ≠ 0) :
    ∃ (c_cir : ℂ) (R_cir : ℝ), 0 < R_cir ∧
      (∀ z ∈ Metric.closedBall z₀ δ, ∀ w ∈ Metric.sphere c_cir R_cir, (P z).eval w ≠ 0) ∧
      (∀ z ∈ Metric.closedBall z₀ δ,
        ((P z).roots.filter (fun w => w.im < 0)).sum =
          (2 * Real.pi * Complex.I)⁻¹ *
            ∮ w in C(c_cir, R_cir),
              w * ((P z).derivative.eval w / (P z).eval w)) := by
  let Kz : Set ℂ := Metric.closedBall z₀ δ
  have hsum_coeff_cont : ContinuousOn
      (fun z => 1 + ∑ k ∈ Finset.range r_deg, ‖(P z).coeff k‖) Kz :=
    continuousOn_const.add (contOn_sum (Finset.range r_deg)
      (fun k z => ‖(P z).coeff k‖) fun k _ => (hcoeff_cont k).norm)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall z₀ δ).exists_bound_of_continuousOn hsum_coeff_cont
  let M_rad : ℝ := max 1 M₀ + 1
  have hM_rad_pos : 0 < M_rad := by dsimp only [M_rad]; positivity
  have hroot_bd : ∀ z ∈ Kz, ∀ w ∈ (P z).roots, ‖w‖ < M_rad := by
    intro z hz w hw
    have h1 := cauchy_root_bound _ (hP_monic z hz) w (Polynomial.isRoot_of_mem_roots hw)
    rw [hP_deg z hz] at h1
    have h2 : ‖1 + ∑ k ∈ Finset.range r_deg, ‖(P z).coeff k‖‖ ≤ M₀ := hM₀ z hz
    have hnonneg : 0 ≤ 1 + ∑ k ∈ Finset.range r_deg, ‖(P z).coeff k‖ := by
      have : 0 ≤ ∑ k ∈ Finset.range r_deg, ‖(P z).coeff k‖ :=
        Finset.sum_nonneg fun k _ => norm_nonneg _
      linarith
    rw [Real.norm_of_nonneg hnonneg] at h2
    have h3 : M₀ ≤ max 1 M₀ := le_max_right 1 M₀
    dsimp only [M_rad]
    linarith
  let P_eval : ℂ × ℂ → ℂ := fun p => (P p.1).eval p.2
  have hP_cont : ContinuousOn P_eval (Kz ×ˢ Set.univ) := by
    have hsum_cont : ContinuousOn
        (fun p : ℂ × ℂ => ∑ k ∈ Finset.range (r_deg + 1), (P p.1).coeff k * p.2 ^ k)
        (Kz ×ˢ Set.univ) :=
      contOn_sum (Finset.range (r_deg + 1))
        (fun k (p : ℂ × ℂ) => (P p.1).coeff k * p.2 ^ k) fun k _ =>
        ((hcoeff_cont k).comp continuousOn_fst (fun (p : ℂ × ℂ) (hp : p ∈ Kz ×ˢ Set.univ) => hp.1)).mul
          (continuousOn_snd.pow k)
    refine hsum_cont.congr fun p hp => ?_
    simp only [P_eval]
    rw [Polynomial.eval_eq_sum_range, hP_deg p.1 hp.1]
  obtain ⟨ε, hε_pos, hstrip_ne⟩ := exists_real_axis_strip hδ hM_rad_pos hP_cont hP_noreal
  let R₀ : ℝ := (2 * M_rad ^ 2) / ε + M_rad + ε + 1
  let c_cir : ℂ := -(R₀ : ℂ) * Complex.I
  let R_cir : ℝ := R₀ - ε / 2
  have hR₀_big : ε < R₀ := by
    dsimp only [R₀]
    have : 0 ≤ (2 * M_rad ^ 2) / ε := by positivity
    linarith
  have hR_cir_pos : 0 < R_cir := by dsimp only [R_cir]; linarith
  have hcl_im_neg : ∀ w ∈ Metric.closedBall c_cir R_cir, w.im < 0 := by
    intro w hw
    have hdist : ‖w - c_cir‖ ≤ R_cir := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
    have him : |w.im - c_cir.im| ≤ ‖w - c_cir‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - c_cir)
    have hc_im : c_cir.im = -R₀ := by simp [c_cir]
    rw [hc_im] at him
    have hR_cir_def : R_cir = R₀ - ε / 2 := rfl
    linarith only [(abs_le.mp him).2, hdist, hR_cir_def, hε_pos]
  have hbox_in_ball : ∀ w : ℂ, ‖w‖ < M_rad → w.im < -ε → w ∈ Metric.ball c_cir R_cir := by
    intro w hwn hwim
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖w - c_cir‖ ^ 2 < R_cir ^ 2 := by
      have hre : (w - c_cir).re = w.re := by simp [c_cir]
      have him : (w - c_cir).im = w.im + R₀ := by simp [c_cir]
      have hnsq : ‖w - c_cir‖ ^ 2 = w.re ^ 2 + (w.im + R₀) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
      have hwsq : w.re ^ 2 + w.im ^ 2 < M_rad ^ 2 := by
        have : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [this]
        exact sq_lt_sq' (by linarith [norm_nonneg w]) hwn
      have h2R₀ : 2 * M_rad ^ 2 < R₀ * ε :=
        (div_lt_iff₀ hε_pos).mp (by dsimp only [R₀]; linarith only [hM_rad_pos, hε_pos])
      have hR₀_pos : 0 < R₀ := by linarith only [hR₀_big, hε_pos]
      have h_im_term : 2 * R₀ * w.im < -2 * R₀ * ε := by nlinarith only [hR₀_pos, hwim]
      have hsq_exp : R_cir ^ 2 = R₀ ^ 2 - R₀ * ε + ε ^ 2 / 4 := by dsimp only [R_cir]; ring
      have h_lhs : w.re ^ 2 + (w.im + R₀) ^ 2 = (w.re ^ 2 + w.im ^ 2) + 2 * R₀ * w.im + R₀ ^ 2 := by ring
      have hε2 : 0 ≤ ε ^ 2 / 4 := by positivity
      have hM2 : 0 ≤ M_rad ^ 2 := sq_nonneg M_rad
      linarith only [hnsq, hsq_exp, h_lhs, hwsq, h2R₀, h_im_term, hε2, hM2]
    exact lt_of_pow_lt_pow_left₀ 2 hR_cir_pos.le hsq
  have hsp_ne : ∀ z ∈ Kz, ∀ w ∈ Metric.sphere c_cir R_cir, P_eval (z, w) ≠ 0 := by
    intro z hz w hw h0
    have hroot : w ∈ (P z).roots :=
      (Polynomial.mem_roots (hP_monic z hz).ne_zero).mpr h0
    have hwn : ‖w‖ < M_rad := hroot_bd z hz w hroot
    have hre : |w.re| ≤ M_rad := (Complex.abs_re_le_norm w).trans hwn.le
    have hwim_neg : w.im < 0 := hcl_im_neg w (Metric.sphere_subset_closedBall hw)
    have hwim_lt : w.im < -ε := by
      by_contra hge
      exact hstrip_ne z hz w hre (abs_le.mpr ⟨by linarith, by linarith⟩) h0
    have hin : w ∈ Metric.ball c_cir R_cir := hbox_in_ball w hwn hwim_lt
    have hdist_eq : dist w c_cir = R_cir := Metric.mem_sphere.mp hw
    have hdist_lt : dist w c_cir < R_cir := Metric.mem_ball.mp hin
    linarith
  refine ⟨c_cir, R_cir, hR_cir_pos, hsp_ne, fun z hz => ?_⟩
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [circleIntegral_mul_logDeriv_monic _ (hP_monic z hz) c_cir R_cir hR_cir_pos
    (hsp_ne z hz), inv_mul_cancel_left₀ h2pi]
  congr 1
  refine Multiset.filter_congr fun w hw => ?_
  constructor
  · intro hwim
    have hwn : ‖w‖ < M_rad := hroot_bd z hz w hw
    have hre : |w.re| ≤ M_rad := (Complex.abs_re_le_norm w).trans hwn.le
    have hne0 : P_eval (z, w) = 0 := Polynomial.isRoot_of_mem_roots hw
    have hwim_lt : w.im < -ε := by
      by_contra hge
      exact hstrip_ne z hz w hre (abs_le.mpr ⟨by linarith, by linarith⟩) hne0
    exact hbox_in_ball w hwn hwim_lt
  · intro hball
    exact hcl_im_neg w (Metric.ball_subset_closedBall hball)

/-- Holomorphicity of a circle integral of a rational polynomial family in `w`. -/
private lemma differentiableAt_circleIntegral_rat_poly (r_deg : ℕ) (c_fn : ℕ → ℂ → ℂ)
    {z₀ c_cir : ℂ} {δ R_cir : ℝ} (hδ : 0 < δ) (hR_cir_pos : 0 < R_cir)
    (hc_cont : ∀ k, ContinuousOn (c_fn k) (Metric.closedBall z₀ δ))
    (hc_holo : ∀ k, DifferentiableOn ℂ (c_fn k) (Metric.ball z₀ δ))
    (hD_ne_sp : ∀ z ∈ Metric.closedBall z₀ δ, ∀ w ∈ Metric.sphere c_cir R_cir,
      (∑ k ∈ Finset.range (r_deg + 1), c_fn k z * w ^ k) ≠ 0) :
    DifferentiableAt ℂ (fun z => (2 * Real.pi * Complex.I)⁻¹ *
      ∮ w in C(c_cir, R_cir),
        (w * ∑ k ∈ Finset.range (r_deg + 1), ((k + 1 : ℂ) * c_fn (k + 1) z) * w ^ k) /
        (∑ k ∈ Finset.range (r_deg + 1), c_fn k z * w ^ k)) z₀ := by
  have hδ₂ : 0 < δ / 2 := half_pos hδ
  have hKs_sub : Metric.closedBall z₀ (δ / 2) ⊆ Metric.closedBall z₀ δ :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hc_deriv_cont : ∀ k, ContinuousOn (deriv (c_fn k)) (Metric.closedBall z₀ (δ / 2)) :=
    fun k => ((hc_holo k).deriv Metric.isOpen_ball).continuousOn.mono
      (Metric.closedBall_subset_ball (by linarith))
  have hc_hasDeriv : ∀ k, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (c_fn k) (deriv (c_fn k) z) z :=
    fun k z hz => ((hc_holo k z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  let N_fn : ℂ → ℂ → ℂ := fun z w =>
    w * ∑ k ∈ Finset.range (r_deg + 1), ((k + 1 : ℂ) * c_fn (k + 1) z) * w ^ k
  let D_fn : ℂ → ℂ → ℂ := fun z w =>
    ∑ k ∈ Finset.range (r_deg + 1), c_fn k z * w ^ k
  let N'_fn : ℂ → ℂ → ℂ := fun z w =>
    w * ∑ k ∈ Finset.range (r_deg + 1), ((k + 1 : ℂ) * deriv (c_fn (k + 1)) z) * w ^ k
  let D'_fn : ℂ → ℂ → ℂ := fun z w =>
    ∑ k ∈ Finset.range (r_deg + 1), deriv (c_fn k) z * w ^ k
  let F : ℂ → ℂ → ℂ := fun z w => N_fn z w / D_fn z w
  let F' : ℂ → ℂ → ℂ := fun z w =>
    (N'_fn z w * D_fn z w - N_fn z w * D'_fn z w) / (D_fn z w) ^ 2
  have hF_hasDeriv : ∀ w ∈ Metric.sphere c_cir R_cir, ∀ z ∈ Metric.ball z₀ (δ / 2),
      HasDerivAt (fun ζ => F ζ w) (F' z w) z := by
    intro w hw z hz
    have hz_big : z ∈ Metric.ball z₀ δ := Metric.ball_subset_ball (by linarith) hz
    have hN_d : HasDerivAt (fun ζ => N_fn ζ w) (N'_fn z w) z := by
      refine HasDerivAt.const_mul w (HasDerivAt.fun_sum fun k _ => ?_)
      exact ((hc_hasDeriv (k + 1) z hz_big).const_mul (k + 1 : ℂ)).mul_const (w ^ k)
    have hD_d : HasDerivAt (fun ζ => D_fn ζ w) (D'_fn z w) z :=
      HasDerivAt.fun_sum fun k _ => (hc_hasDeriv k z hz_big).mul_const (w ^ k)
    exact hN_d.div hD_d (hD_ne_sp z (Metric.ball_subset_closedBall hz_big) w hw)
  have hF'_cont : ContinuousOn (fun p : ℂ × ℂ => F' p.1 p.2)
      (Metric.closedBall z₀ (δ / 2) ×ˢ Metric.sphere c_cir R_cir) := by
    let Sprod : Set (ℂ × ℂ) := Metric.closedBall z₀ (δ / 2) ×ˢ Metric.sphere c_cir R_cir
    have hN_c : ContinuousOn (fun p : ℂ × ℂ => N_fn p.1 p.2) Sprod :=
      continuousOn_snd.mul (contOn_sum (Finset.range (r_deg + 1))
        (fun k (p : ℂ × ℂ) => ((k + 1 : ℂ) * c_fn (k + 1) p.1) * p.2 ^ k) fun k _ =>
        (continuousOn_const.mul (((hc_cont (k + 1)).mono hKs_sub).comp continuousOn_fst
          (fun (p : ℂ × ℂ) (hp : p ∈ Sprod) => hp.1))).mul (continuousOn_snd.pow k))
    have hD_c : ContinuousOn (fun p : ℂ × ℂ => D_fn p.1 p.2) Sprod :=
      contOn_sum (Finset.range (r_deg + 1))
        (fun k (p : ℂ × ℂ) => c_fn k p.1 * p.2 ^ k) fun k _ =>
        (((hc_cont k).mono hKs_sub).comp continuousOn_fst
          (fun (p : ℂ × ℂ) (hp : p ∈ Sprod) => hp.1)).mul (continuousOn_snd.pow k)
    have hN'_c : ContinuousOn (fun p : ℂ × ℂ => N'_fn p.1 p.2) Sprod :=
      continuousOn_snd.mul (contOn_sum (Finset.range (r_deg + 1))
        (fun k (p : ℂ × ℂ) => ((k + 1 : ℂ) * deriv (c_fn (k + 1)) p.1) * p.2 ^ k) fun k _ =>
        (continuousOn_const.mul ((hc_deriv_cont (k + 1)).comp continuousOn_fst
          (fun (p : ℂ × ℂ) (hp : p ∈ Sprod) => hp.1))).mul (continuousOn_snd.pow k))
    have hD'_c : ContinuousOn (fun p : ℂ × ℂ => D'_fn p.1 p.2) Sprod :=
      contOn_sum (Finset.range (r_deg + 1))
        (fun k (p : ℂ × ℂ) => deriv (c_fn k) p.1 * p.2 ^ k) fun k _ =>
        ((hc_deriv_cont k).comp continuousOn_fst
          (fun (p : ℂ × ℂ) (hp : p ∈ Sprod) => hp.1)).mul (continuousOn_snd.pow k)
    change ContinuousOn (fun p : ℂ × ℂ =>
      (N'_fn p.1 p.2 * D_fn p.1 p.2 - N_fn p.1 p.2 * D'_fn p.1 p.2) / (D_fn p.1 p.2) ^ 2) Sprod
    refine ((hN'_c.mul hD_c).sub (hN_c.mul hD'_c)).div (hD_c.pow 2) fun p hp => ?_
    exact pow_ne_zero 2 (hD_ne_sp p.1 (hKs_sub hp.1) p.2 hp.2)
  obtain ⟨B_F', hB_F'⟩ :=
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hF'_cont
  have hF_cont_w : ∀ z ∈ Metric.closedBall z₀ δ,
      ContinuousOn (fun w => F z w) (Metric.sphere c_cir R_cir) := by
    intro z hz
    have hN_w : ContinuousOn (fun w => N_fn z w) (Metric.sphere c_cir R_cir) :=
      continuousOn_id.mul (contOn_sum (Finset.range (r_deg + 1))
        (fun k (w : ℂ) => ((k + 1 : ℂ) * c_fn (k + 1) z) * w ^ k) fun k _ =>
        continuousOn_const.mul (continuousOn_id.pow k))
    have hD_w : ContinuousOn (fun w => D_fn z w) (Metric.sphere c_cir R_cir) :=
      contOn_sum (Finset.range (r_deg + 1))
        (fun k (w : ℂ) => c_fn k z * w ^ k) fun k _ =>
        continuousOn_const.mul (continuousOn_id.pow k)
    exact hN_w.div hD_w fun w hw => hD_ne_sp z hz w hw
  have hI_hasDeriv : HasDerivAt (fun z => ∮ w in C(c_cir, R_cir), F z w)
      (∮ w in C(c_cir, R_cir), F' z₀ w) z₀ := by
    refine (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le (bound := fun _ => B_F')
      (s := Metric.ball z₀ (δ / 2)) (Metric.ball_mem_nhds z₀ hδ₂) ?_ ?_ ?_ ?_
      (circleIntegrable_const B_F' c_cir R_cir) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z₀ hδ₂] with z hz
      exact ((hF_cont_w z (hKs_sub (Metric.ball_subset_closedBall hz))).comp_continuous
        (continuous_circleMap c_cir R_cir)
        (fun θ => circleMap_mem_sphere c_cir hR_cir_pos.le θ)).aestronglyMeasurable
    · exact (hF_cont_w z₀ (Metric.mem_closedBall_self hδ.le)).circleIntegrable hR_cir_pos.le
    · exact (hF'_cont.comp_continuous (continuous_const.prodMk (continuous_circleMap c_cir R_cir))
        (fun θ => ⟨Metric.mem_closedBall_self hδ₂.le,
          circleMap_mem_sphere c_cir hR_cir_pos.le θ⟩)).aestronglyMeasurable
    · intro w hw z hz
      rw [abs_of_pos hR_cir_pos] at hw
      exact hB_F' (z, w) ⟨Metric.ball_subset_closedBall hz, hw⟩
    · intro w hw z hz
      rw [abs_of_pos hR_cir_pos] at hw
      exact hF_hasDeriv w hw z hz
  exact (hI_hasDeriv.const_mul (2 * Real.pi * Complex.I)⁻¹).differentiableAt

set_option maxHeartbeats 800000 in
/-- Generic holomorphicity of the lower-half-plane root sum of a holomorphic monic polynomial family. -/
private lemma differentiableAt_lowerEigSum_poly (r_deg : ℕ) (P : ℂ → ℂ[X])
    {z₀ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hP_monic : ∀ z ∈ Metric.closedBall z₀ δ, (P z).Monic)
    (hP_deg : ∀ z ∈ Metric.closedBall z₀ δ, (P z).natDegree = r_deg)
    (hc_cont : ∀ k, ContinuousOn (fun z => (P z).coeff k) (Metric.closedBall z₀ δ))
    (hc_holo : ∀ k, DifferentiableOn ℂ (fun z => (P z).coeff k) (Metric.ball z₀ δ))
    (hP_noreal : ∀ z ∈ Metric.closedBall z₀ δ, ∀ r : ℝ, (P z).eval (r : ℂ) ≠ 0) :
    DifferentiableAt ℂ (fun z => ((P z).roots.filter (fun w => w.im < 0)).sum) z₀ := by
  obtain ⟨c_cir, R_cir, hR_cir_pos, hsp_ne, hP_eq_int⟩ :=
    exists_lower_circle_poly r_deg P hδ hP_monic hP_deg hc_cont hP_noreal
  have hN_eq : ∀ z ∈ Metric.closedBall z₀ δ, ∀ w,
      w * (∑ k ∈ Finset.range (r_deg + 1), ((k + 1 : ℂ) * (P z).coeff (k + 1)) * w ^ k) =
        w * (P z).derivative.eval w := by
    intro z hz w
    refine congrArg (w * ·) ?_
    have hdeg_lt : (P z).derivative.natDegree < r_deg + 1 :=
      Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le (P z)).trans
        ((Nat.sub_le _ 1).trans (hP_deg z hz).le))
    rw [Polynomial.eval_eq_sum_range' hdeg_lt]
    refine Finset.sum_congr rfl fun k _ => by
      rw [Polynomial.coeff_derivative]; ring
  have hD_eq : ∀ z ∈ Metric.closedBall z₀ δ, ∀ w,
      (∑ k ∈ Finset.range (r_deg + 1), (P z).coeff k * w ^ k) = (P z).eval w := by
    intro z hz w
    have hdeg_lt : (P z).natDegree < r_deg + 1 :=
      Nat.lt_succ_of_le (hP_deg z hz).le
    exact (Polynomial.eval_eq_sum_range' hdeg_lt w).symm
  have hdiff_int := differentiableAt_circleIntegral_rat_poly r_deg (fun k z => (P z).coeff k)
    hδ hR_cir_pos hc_cont hc_holo
    (fun z hz w hw => by rw [hD_eq z hz w]; exact hsp_ne z hz w hw)
  refine hdiff_int.congr_of_eventuallyEq ?_
  filter_upwards [Metric.closedBall_mem_nhds z₀ hδ] with z hz
  rw [hP_eq_int z hz]
  refine congrArg ((2 * Real.pi * Complex.I)⁻¹ * ·) ?_
  refine circleIntegral.integral_congr hR_cir_pos.le fun w _ => ?_
  rw [hN_eq z hz w, hD_eq z hz w, mul_div_assoc]

/-- Holomorphicity of `lowerEigSum` on the open upper half-plane `{z | 0 < z.im}`. -/
lemma differentiableOn_lowerEigSum {d : ℕ} (a_vec : Fin d → ℝ) {S : Mat d} (hS : S.IsHermitian) :
    DifferentiableOn ℂ (lowerEigSum a_vec S) {z : ℂ | 0 < z.im} := by
  have heq : lowerEigSum a_vec S =
      fun z => ((redResProd a_vec hS z).charpoly.roots.filter (fun w => w.im < 0)).sum :=
    funext (lowerEigSum_eq_red a_vec hS)
  rw [heq]
  intro z₀ hz₀
  have hδ : 0 < z₀.im / 2 := half_pos hz₀
  have hKz_im : ∀ z ∈ Metric.closedBall z₀ (z₀.im / 2), 0 < z.im := by
    intro z hz
    have hdist : ‖z - z₀‖ ≤ z₀.im / 2 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    have him : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - z₀)
    linarith [(abs_le.mp him).1]
  have hM_cont := redResProd_continuousOn a_vec hS hKz_im
  refine (differentiableAt_lowerEigSum_poly
    (Fintype.card {i : Fin d // hS.eigenvalues i ≠ 0})
    (fun z => (redResProd a_vec hS z).charpoly)
    hδ
    (fun z _ => Matrix.charpoly_monic _)
    (fun z _ => Matrix.charpoly_natDegree_eq_dim _)
    (fun k => (continuous_charpoly_coeff k).comp_continuousOn hM_cont)
    (fun k z hz => (differentiableAt_charpoly_coeff (redResProd a_vec hS) z
      (redResProd_differentiableAt a_vec hS (hKz_im z (Metric.ball_subset_closedBall hz))) k).differentiableWithinAt)
    (fun z hz => redResProd_no_real_eigenvalue a_vec hS (hKz_im z hz))).differentiableWithinAt

end PinchingInternal
end Conjectures.QuantumProblems.BmvWordLower
end

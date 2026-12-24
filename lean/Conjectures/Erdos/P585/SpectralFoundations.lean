import Mathlib

/-!
# Spectral Foundations for Erdos Problem 585

This file establishes three self-contained spectral and discrepancy inequalities on finite vertex sets:
1. Schur's test (`schur_test_l2`, `schur_test_bilinear`, `schur_test_iter`, `schur_test_matrix_pow`)
   for bounding operator norms and iterated walks of finite real matrices.
2. Degree-weighted Cheeger's inequality (`cheeger_inequality`, External E8) relating conductance
   to the normalized Dirichlet energy of mean-zero functions.
3. Bilu-Linial converse expander mixing lemma (`bilu_linial_converse`, External E7 / Lemma 5.4)
   upgrading cut-discrepancy bounds on disjoint subsets to a spectral norm bound with logarithmic loss.
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators

/-! ## Section 1: Schur's Test and Iterated Spectral Bounds -/

/-- Matrix-vector product for a finite matrix `A : V → W → ℝ`. -/
def matVec {V W : Type*} [Fintype W] (A : V → W → ℝ) (x : W → ℝ) (u : V) : ℝ :=
  ∑ v, A u v * x v

/-- Schur's test in `ℓ²`: a finite matrix with row `ℓ¹`-norms at most `R` and column `ℓ¹`-norms
at most `C` has operator norm at most `√(R * C)`. -/
theorem schur_test_l2 {V W : Type*} [Fintype V] [Fintype W]
    (A : V → W → ℝ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ u, ∑ v, |A u v| ≤ R)
    (hcol : ∀ v, ∑ u, |A u v| ≤ C)
    (x : W → ℝ) :
    ∑ u, (∑ v, A u v * x v) ^ 2 ≤ R * C * ∑ v, (x v) ^ 2 := by
  have _ : 0 ≤ C := hC
  have hrow_step : ∀ u : V,
      (∑ v, A u v * x v) ^ 2 ≤ R * ∑ v, |A u v| * (x v) ^ 2 := by
    intro u
    have h1 : |∑ v, A u v * x v| ≤ ∑ v, |A u v| * |x v| := by
      calc |∑ v, A u v * x v|
          ≤ ∑ v, |A u v * x v| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ v, |A u v| * |x v| := by
            refine Finset.sum_congr rfl fun v _ => abs_mul (A u v) (x v)
    have h2 : (∑ v, A u v * x v) ^ 2 ≤ (∑ v, |A u v| * |x v|) ^ 2 := by
      have hsq : |∑ v, A u v * x v| ^ 2 ≤ (∑ v, |A u v| * |x v|) ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa [sq_abs] using hsq
    have hcs :
        (∑ v : W, Real.sqrt |A u v| * (Real.sqrt |A u v| * |x v|)) ^ 2 ≤
          (∑ v : W, Real.sqrt |A u v| ^ 2) *
            (∑ v : W, (Real.sqrt |A u v| * |x v|) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hcs' :
        (∑ v, |A u v| * |x v|) ^ 2 ≤
          (∑ v, |A u v|) * (∑ v, |A u v| * (x v) ^ 2) := by
      convert hcs using 2
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Real.sq_sqrt (abs_nonneg _)]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    have hnonneg : 0 ≤ ∑ v, |A u v| * (x v) ^ 2 :=
      Finset.sum_nonneg fun v _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
    calc (∑ v, A u v * x v) ^ 2
        ≤ (∑ v, |A u v| * |x v|) ^ 2 := h2
      _ ≤ (∑ v, |A u v|) * (∑ v, |A u v| * (x v) ^ 2) := hcs'
      _ ≤ R * ∑ v, |A u v| * (x v) ^ 2 := mul_le_mul_of_nonneg_right (hrow u) hnonneg
  calc ∑ u, (∑ v, A u v * x v) ^ 2
      ≤ ∑ u, R * ∑ v, |A u v| * (x v) ^ 2 := Finset.sum_le_sum fun u _ => hrow_step u
    _ = R * ∑ u, ∑ v, |A u v| * (x v) ^ 2 := by rw [← Finset.mul_sum]
    _ = R * ∑ v, ∑ u, |A u v| * (x v) ^ 2 := by rw [Finset.sum_comm]
    _ = R * ∑ v, (∑ u, |A u v|) * (x v) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
    _ ≤ R * ∑ v, C * (x v) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hR
        exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hcol v) (sq_nonneg _)
    _ = R * C * ∑ v, (x v) ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- Squared bilinear form version of Schur's test. -/
theorem schur_test_bilinear_sq {V W : Type*} [Fintype V] [Fintype W]
    (A : V → W → ℝ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ u, ∑ v, |A u v| ≤ R)
    (hcol : ∀ v, ∑ u, |A u v| ≤ C)
    (x : V → ℝ) (y : W → ℝ) :
    (∑ u, ∑ v, x u * A u v * y v) ^ 2 ≤
      R * C * (∑ u, (x u) ^ 2) * (∑ v, (y v) ^ 2) := by
  have hrewrite :
      ∑ u, ∑ v, x u * A u v * y v = ∑ u, x u * (∑ v, A u v * y v) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hrewrite]
  have hcs :
      (∑ u, x u * (∑ v, A u v * y v)) ^ 2 ≤
        (∑ u, (x u) ^ 2) * (∑ u, (∑ v, A u v * y v) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hschur := schur_test_l2 A hR hC hrow hcol y
  have hx0 : 0 ≤ ∑ u, (x u) ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  calc (∑ u, x u * (∑ v, A u v * y v)) ^ 2
      ≤ (∑ u, (x u) ^ 2) * (∑ u, (∑ v, A u v * y v) ^ 2) := hcs
    _ ≤ (∑ u, (x u) ^ 2) * (R * C * ∑ v, (y v) ^ 2) :=
        mul_le_mul_of_nonneg_left hschur hx0
    _ = R * C * (∑ u, (x u) ^ 2) * (∑ v, (y v) ^ 2) := by ring

/-- Bilinear form version of Schur's test. -/
theorem schur_test_bilinear {V W : Type*} [Fintype V] [Fintype W]
    (A : V → W → ℝ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ u, ∑ v, |A u v| ≤ R)
    (hcol : ∀ v, ∑ u, |A u v| ≤ C)
    (x : V → ℝ) (y : W → ℝ) :
    |∑ u, ∑ v, x u * A u v * y v| ≤
      Real.sqrt (R * C) * Real.sqrt (∑ u, (x u) ^ 2) * Real.sqrt (∑ v, (y v) ^ 2) := by
  have hsq := schur_test_bilinear_sq A hR hC hrow hcol x y
  have hRC : 0 ≤ R * C := mul_nonneg hR hC
  have hx0 : 0 ≤ ∑ u, (x u) ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  have hy0 : 0 ≤ ∑ v, (y v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hrhs_nonneg :
      0 ≤ Real.sqrt (R * C) * Real.sqrt (∑ u, (x u) ^ 2) * Real.sqrt (∑ v, (y v) ^ 2) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hsq' :
      |∑ u, ∑ v, x u * A u v * y v| ^ 2 ≤
        (Real.sqrt (R * C) * Real.sqrt (∑ u, (x u) ^ 2) * Real.sqrt (∑ v, (y v) ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hRC, Real.sq_sqrt hx0, Real.sq_sqrt hy0]
    exact hsq
  nlinarith [sq_nonneg (|∑ u, ∑ v, x u * A u v * y v| -
    Real.sqrt (R * C) * Real.sqrt (∑ u, (x u) ^ 2) * Real.sqrt (∑ v, (y v) ^ 2)), abs_nonneg (∑ u, ∑ v, x u * A u v * y v)]

/-- Iterated `k`-step Schur's test in `ℓ²` for a square matrix `A : V → V → ℝ`. -/
theorem schur_test_iter {V : Type*} [Fintype V]
    (A : V → V → ℝ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ u, ∑ v, |A u v| ≤ R)
    (hcol : ∀ v, ∑ u, |A u v| ≤ C)
    (k : ℕ) (x : V → ℝ) :
    ∑ u, ((matVec A)^[k] x u) ^ 2 ≤ (R * C) ^ k * ∑ u, (x u) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := schur_test_l2 A hR hC hrow hcol ((matVec A)^[k] x)
    have hRC : 0 ≤ R * C := mul_nonneg hR hC
    calc ∑ u, (matVec A ((matVec A)^[k] x) u) ^ 2
        ≤ R * C * ∑ u, ((matVec A)^[k] x u) ^ 2 := hstep
      _ ≤ R * C * ((R * C) ^ k * ∑ u, (x u) ^ 2) := mul_le_mul_of_nonneg_left ih hRC
      _ = (R * C) ^ (k + 1) * ∑ u, (x u) ^ 2 := by ring

/-- Iterated `k`-step bilinear Schur's test for a square matrix `A : V → V → ℝ`. -/
theorem schur_test_iter_bilinear {V : Type*} [Fintype V]
    (A : V → V → ℝ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ u, ∑ v, |A u v| ≤ R)
    (hcol : ∀ v, ∑ u, |A u v| ≤ C)
    (k : ℕ) (x y : V → ℝ) :
    |∑ u, x u * (matVec A)^[k] y u| ≤
      (Real.sqrt (R * C)) ^ k * Real.sqrt (∑ u, (x u) ^ 2) * Real.sqrt (∑ u, (y u) ^ 2) := by
  have hcs :
      (∑ u, x u * (matVec A)^[k] y u) ^ 2 ≤
        (∑ u, (x u) ^ 2) * (∑ u, ((matVec A)^[k] y u) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hiter := schur_test_iter A hR hC hrow hcol k y
  have hRC : 0 ≤ R * C := mul_nonneg hR hC
  have hx0 : 0 ≤ ∑ u, (x u) ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  have hy0 : 0 ≤ ∑ u, (y u) ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  have hrhs_nonneg :
      0 ≤ (Real.sqrt (R * C)) ^ k * Real.sqrt (∑ u, (x u) ^ 2) * Real.sqrt (∑ u, (y u) ^ 2) :=
    mul_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  have hsq :
      |∑ u, x u * (matVec A)^[k] y u| ^ 2 ≤
        ((Real.sqrt (R * C)) ^ k * Real.sqrt (∑ u, (x u) ^ 2) *
          Real.sqrt (∑ u, (y u) ^ 2)) ^ 2 := by
    rw [sq_abs, mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
      Real.sq_sqrt hRC, Real.sq_sqrt hx0, Real.sq_sqrt hy0]
    calc (∑ u, x u * (matVec A)^[k] y u) ^ 2
        ≤ (∑ u, (x u) ^ 2) * (∑ u, ((matVec A)^[k] y u) ^ 2) := hcs
      _ ≤ (∑ u, (x u) ^ 2) * ((R * C) ^ k * ∑ u, (y u) ^ 2) :=
          mul_le_mul_of_nonneg_left hiter hx0
      _ = (R * C) ^ k * (∑ u, (x u) ^ 2) * (∑ u, (y u) ^ 2) := by ring
  nlinarith [abs_nonneg (∑ u, x u * (matVec A)^[k] y u)]

private lemma matrix_pow_mulVec_eq_iterate {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (k : ℕ) (x : V → ℝ) :
    (A ^ k).mulVec x = (matVec (fun u v => A u v))^[k] x := by
  induction k with
  | zero =>
    simp [Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply']
    funext u
    simp [Matrix.mulVec, dotProduct, matVec]

/-- Iterated `k`-step Schur's test stated directly for matrix powers `(A ^ k).mulVec x`. -/
theorem schur_test_matrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ u, ∑ v, |A u v| ≤ R)
    (hcol : ∀ v, ∑ u, |A u v| ≤ C)
    (k : ℕ) (x : V → ℝ) :
    ∑ u, ((A ^ k).mulVec x u) ^ 2 ≤ (R * C) ^ k * ∑ u, (x u) ^ 2 := by
  rw [matrix_pow_mulVec_eq_iterate]
  exact schur_test_iter (fun u v => A u v) hR hC hrow hcol k x

/-- Iterated `k`-step bilinear Schur's test for matrix powers `A ^ k`. -/
theorem schur_test_matrix_pow_bilinear {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ u, ∑ v, |A u v| ≤ R)
    (hcol : ∀ v, ∑ u, |A u v| ≤ C)
    (k : ℕ) (x y : V → ℝ) :
    |∑ u, x u * (A ^ k).mulVec y u| ≤
      (Real.sqrt (R * C)) ^ k * Real.sqrt (∑ u, (x u) ^ 2) * Real.sqrt (∑ u, (y u) ^ 2) := by
  rw [matrix_pow_mulVec_eq_iterate]
  exact schur_test_iter_bilinear (fun u v => A u v) hR hC hrow hcol k x y

/-! ## Section 2: Degree-Weighted Cheeger's Inequality (External E8) -/

/-- Weighted degree of a vertex `u` with respect to edge weights `w`. -/
abbrev weightedDeg {V : Type*} [Fintype V] (w : V → V → ℝ) (u : V) : ℝ :=
  ∑ v, w u v

/-- Weighted volume of a vertex subset `S`. -/
abbrev weightedVol {V : Type*} [Fintype V] (w : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ u ∈ S, weightedDeg w u

/-- Weighted cut leaving a vertex subset `S`. -/
abbrev weightedCut {V : Type*} [Fintype V] [DecidableEq V] (w : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, w u v

/-- Existence of a weighted median for any function `f : V → ℝ` and nonnegative weights `d : V → ℝ`. -/
private lemma exists_weighted_median {V : Type*} [Fintype V] [DecidableEq V]
    (d f : V → ℝ) (hd : ∀ u, 0 ≤ d u) :
    ∃ m : ℝ,
      2 * ∑ u ∈ Finset.univ.filter (fun u => m < f u), d u ≤ ∑ u, d u ∧
      2 * ∑ u ∈ Finset.univ.filter (fun u => f u < m), d u ≤ ∑ u, d u := by
  by_cases hne : (Finset.univ : Finset V).Nonempty
  · let T : Finset ℝ := Finset.univ.image f
    have hTne : T.Nonempty := hne.image f
    let A : Finset ℝ := T.filter fun t =>
      ∑ u, d u ≤ 2 * ∑ u ∈ Finset.univ.filter (fun u => f u ≤ t), d u
    have hAne : A.Nonempty := by
      refine ⟨T.max' hTne, Finset.mem_filter.mpr ⟨Finset.max'_mem T hTne, ?_⟩⟩
      have hfilt :
          Finset.univ.filter (fun u => f u ≤ T.max' hTne) = Finset.univ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Finset.le_max' T (f u) (Finset.mem_image_of_mem f (Finset.mem_univ u))
      rw [hfilt]
      have htot : 0 ≤ ∑ u, d u := Finset.sum_nonneg fun u _ => hd u
      linarith
    let m : ℝ := A.min' hAne
    have hm_mem : m ∈ A := Finset.min'_mem A hAne
    have hm_ge :
        ∑ u, d u ≤ 2 * ∑ u ∈ Finset.univ.filter (fun u => f u ≤ m), d u :=
      (Finset.mem_filter.mp hm_mem).2
    refine ⟨m, ?_, ?_⟩
    · have hpart :
          ∑ u ∈ Finset.univ.filter (fun u => f u ≤ m), d u +
            ∑ u ∈ Finset.univ.filter (fun u => m < f u), d u = ∑ u, d u := by
        have hnot :
            Finset.univ.filter (fun u => m < f u) =
              Finset.univ.filter (fun u => ¬ f u ≤ m) := by
          ext u
          simp [not_le]
        rw [hnot]
        exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => f u ≤ m) d
      linarith
    · let Slt : Finset V := Finset.univ.filter (fun u => f u < m)
      by_cases hSlt : Slt.Nonempty
      · let t' : ℝ := (Slt.image f).max' (hSlt.image f)
        have ht'_mem_img : t' ∈ Slt.image f := Finset.max'_mem _ _
        obtain ⟨u₀, hu₀, hfu₀⟩ := Finset.mem_image.mp ht'_mem_img
        have ht'_lt_m : t' < m := by
          rw [← hfu₀]
          exact (Finset.mem_filter.mp hu₀).2
        have ht'_mem_T : t' ∈ T := by
          rw [← hfu₀]
          exact Finset.mem_image_of_mem f (Finset.mem_univ u₀)
        have ht'_not_A : t' ∉ A := by
          intro hmem
          have hle : m ≤ t' := Finset.min'_le A t' hmem
          linarith
        have ht'_lt :
            2 * ∑ u ∈ Finset.univ.filter (fun u => f u ≤ t'), d u < ∑ u, d u := by
          by_contra hge
          exact ht'_not_A (Finset.mem_filter.mpr ⟨ht'_mem_T, not_lt.mp hge⟩)
        have hsub : Slt ⊆ Finset.univ.filter (fun u => f u ≤ t') := by
          intro u hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
          exact Finset.le_max' (Slt.image f) (f u) (Finset.mem_image_of_mem f hu)
        have hsum_le :
            ∑ u ∈ Slt, d u ≤ ∑ u ∈ Finset.univ.filter (fun u => f u ≤ t'), d u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hd u
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hSlt
        have htot : 0 ≤ ∑ u, d u := Finset.sum_nonneg fun u _ => hd u
        have hzero : ∑ u ∈ Slt, d u = 0 := by simp [hSlt]
        change 2 * ∑ u ∈ Slt, d u ≤ ∑ u, d u
        linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, ?_, ?_⟩ <;> simp [hne]

/-- Telescoping sum over `Finset.Ico p r` for any `p ≤ r`. -/
private lemma sum_Ico_sub_succ (t : ℕ → ℝ) {p r : ℕ} (hpr : p ≤ r) :
    ∑ i ∈ Finset.Ico p r, (t (i + 1) - t i) = t r - t p := by
  induction r with
  | zero =>
    have hp : p = 0 := Nat.eq_zero_of_le_zero hpr
    subst hp
    simp
  | succ r ih =>
    by_cases h : p ≤ r
    · rw [Finset.sum_Ico_succ_top h, ih h]
      ring
    · have hp : p = r + 1 := by omega
      subst hp
      simp

/-- Coarea (layer-cake) inequality for nonnegative functions whose positive support has at most
half the total volume. -/
private lemma coarea_inequality {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) {h : ℝ}
    (hw_symm : ∀ u v, w u v = w v u)
    (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (hcond : ∀ S : Finset V, 0 < weightedVol w S →
      2 * weightedVol w S ≤ weightedVol w Finset.univ →
      h * weightedVol w S ≤ weightedCut w S)
    (a : V → ℝ) (ha : ∀ u, 0 ≤ a u)
    (hsupp : 2 * weightedVol w (Finset.univ.filter (fun u => 0 < a u)) ≤
      weightedVol w Finset.univ) :
    h * ∑ u, weightedDeg w u * a u ≤ (1 / 2) * ∑ u, ∑ v, w u v * |a u - a v| := by
  have hdeg_nonneg : ∀ u : V, 0 ≤ weightedDeg w u := fun u =>
    Finset.sum_nonneg fun v _ => hw_nonneg u v
  have hcond' : ∀ S : Finset V,
      2 * weightedVol w S ≤ weightedVol w Finset.univ →
      h * weightedVol w S ≤ weightedCut w S := by
    intro S hvol
    have hv0 : 0 ≤ weightedVol w S := Finset.sum_nonneg fun u _ => hdeg_nonneg u
    rcases lt_or_eq_of_le hv0 with hpos | hzero
    · exact hcond S hpos hvol
    · rw [← hzero, mul_zero]
      exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hw_nonneg u v
  let vals : Finset ℝ := insert 0 (Finset.univ.image a)
  let L : List ℝ := vals.sort (· ≤ ·)
  let t : ℕ → ℝ := fun i => L.getD i 0
  have hL_len : 0 < L.length := by
    have h0 : (0 : ℝ) ∈ vals := Finset.mem_insert_self 0 _
    have hcard : 0 < vals.card := Finset.card_pos.mpr ⟨0, h0⟩
    simpa [L, Finset.length_sort] using hcard
  have hL_le : L.Pairwise (· ≤ ·) := vals.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := vals.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) :=
    (hL_le.and hL_nodup).imp fun h => lt_of_le_of_ne h.1 h.2
  have ht_get : ∀ {i : ℕ} (hi : i < L.length), t i = L[i] := fun hi =>
    List.getD_eq_getElem L 0 hi
  have ht_strict : ∀ {i j : ℕ}, i < j → j < L.length → t i < t j := by
    intro i j hij hj
    have hi : i < L.length := lt_trans hij hj
    rw [ht_get hi, ht_get hj]
    exact List.pairwise_iff_getElem.mp hL_sorted i j hi hj hij
  have ht_le_iff : ∀ {i j : ℕ}, i < L.length → j < L.length → (t i ≤ t j ↔ i ≤ j) := by
    intro i j hi hj
    constructor
    · intro hle
      by_contra hgt
      have hij : j < i := Nat.lt_of_not_ge hgt
      exact not_lt_of_ge hle (ht_strict hij hi)
    · intro hle
      rcases lt_or_eq_of_le hle with hlt | rfl
      · exact le_of_lt (ht_strict hlt hj)
      · exact le_rfl
  have ht_nonneg : ∀ i, i < L.length → 0 ≤ t i := by
    intro i hi
    rw [ht_get hi]
    have hmem : L[i] ∈ vals := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    rcases Finset.mem_insert.mp hmem with h0 | himg
    · linarith
    · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp himg
      rw [← hu]
      exact ha u
  have ht0 : t 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 0 _)
    obtain ⟨j, hj, hLj⟩ := List.mem_iff_getElem.mp h0_mem
    have hle : t 0 ≤ t j := (ht_le_iff hL_len hj).mpr (Nat.zero_le j)
    have htj : t j = 0 := by rw [ht_get hj, hLj]
    have hge : 0 ≤ t 0 := ht_nonneg 0 hL_len
    linarith
  have hex_idx : ∀ u : V, ∃ r < L.length, t r = a u := by
    intro u
    have hmem : a u ∈ L :=
      (Finset.mem_sort (· ≤ ·)).mpr
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ u)))
    obtain ⟨r, hr, hLr⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨r, hr, by rw [ht_get hr, hLr]⟩
  let K : ℕ := L.length - 1
  have hK_add : K + 1 = L.length := Nat.sub_add_cancel hL_len
  let S : ℕ → Finset V := fun i => Finset.univ.filter (fun u => t (i + 1) ≤ a u)
  have ha_repr : ∀ u : V,
      a u = ∑ i ∈ Finset.range K, if u ∈ S i then t (i + 1) - t i else 0 := by
    intro u
    obtain ⟨r, hr, htr⟩ := hex_idx u
    have hfilt :
        (Finset.range K).filter (fun i => u ∈ S i) = Finset.range r := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, S, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hiK, hle⟩
        have hi1 : i + 1 < L.length := by omega
        rw [← htr] at hle
        have hle' : i + 1 ≤ r := (ht_le_iff hi1 hr).mp hle
        omega
      · intro hir
        have hiK : i < K := by omega
        have hi1 : i + 1 < L.length := by omega
        refine ⟨hiK, ?_⟩
        rw [← htr]
        exact (ht_le_iff hi1 hr).mpr (by omega)
    rw [← Finset.sum_filter, hfilt]
    have hIco : Finset.range r = Finset.Ico 0 r := by
      ext i
      simp
    rw [hIco, sum_Ico_sub_succ t (Nat.zero_le r), ht0, sub_zero, htr]
  have hdiff_repr : ∀ u v : V,
      max (a u - a v) 0 =
        ∑ i ∈ Finset.range K, if u ∈ S i ∧ v ∉ S i then t (i + 1) - t i else 0 := by
    intro u v
    obtain ⟨r, hr, htr⟩ := hex_idx u
    obtain ⟨p, hp, htp⟩ := hex_idx v
    have hfilt :
        (Finset.range K).filter (fun i => u ∈ S i ∧ v ∉ S i) = Finset.Ico p r := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, S, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨hiK, hle_u, hnot_v⟩
        have hi1 : i + 1 < L.length := by omega
        rw [← htr] at hle_u
        rw [← htp] at hnot_v
        have h1 : i + 1 ≤ r := (ht_le_iff hi1 hr).mp hle_u
        have h2 : ¬ i + 1 ≤ p := fun hle => hnot_v ((ht_le_iff hi1 hp).mpr hle)
        omega
      · rintro ⟨hpi, hir⟩
        have hiK : i < K := by omega
        have hi1 : i + 1 < L.length := by omega
        refine ⟨hiK, ?_, ?_⟩
        · rw [← htr]
          exact (ht_le_iff hi1 hr).mpr (by omega)
        · rw [← htp]
          intro hle
          have := (ht_le_iff hi1 hp).mp hle
          omega
    rw [← Finset.sum_filter, hfilt]
    by_cases hpr : p ≤ r
    · rw [sum_Ico_sub_succ t hpr, htr, htp]
      have hle : a v ≤ a u := by
        rw [← htr, ← htp]
        exact (ht_le_iff hp hr).mpr hpr
      exact max_eq_left (sub_nonneg.mpr hle)
    · have hrp : r ≤ p := Nat.le_of_not_ge hpr
      have hemp : Finset.Ico p r = ∅ := Finset.Ico_eq_empty_of_le hrp
      rw [hemp, Finset.sum_empty]
      have hle : a u ≤ a v := by
        rw [← htr, ← htp]
        exact (ht_le_iff hr hp).mpr hrp
      exact max_eq_right (sub_nonpos.mpr hle)
  have hvol_sum :
      ∑ u, weightedDeg w u * a u =
        ∑ i ∈ Finset.range K, (t (i + 1) - t i) * weightedVol w (S i) := by
    calc ∑ u, weightedDeg w u * a u
        = ∑ u, weightedDeg w u *
            (∑ i ∈ Finset.range K, if u ∈ S i then t (i + 1) - t i else 0) := by
          refine Finset.sum_congr rfl fun u _ => by rw [ha_repr u]
      _ = ∑ u, ∑ i ∈ Finset.range K,
            if u ∈ S i then (t (i + 1) - t i) * weightedDeg w u else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      _ = ∑ i ∈ Finset.range K, ∑ u,
            if u ∈ S i then (t (i + 1) - t i) * weightedDeg w u else 0 := Finset.sum_comm
      _ = ∑ i ∈ Finset.range K, (t (i + 1) - t i) * weightedVol w (S i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.mul_sum]
  have hcut_sum :
      ∑ i ∈ Finset.range K, (t (i + 1) - t i) * weightedCut w (S i) =
        ∑ u, ∑ v, w u v * max (a u - a v) 0 := by
    have hstep1 : ∀ i ∈ Finset.range K,
        (t (i + 1) - t i) * weightedCut w (S i) =
          ∑ u, ∑ v, if u ∈ S i ∧ v ∉ S i then (t (i + 1) - t i) * w u v else 0 := by
      intro i _
      unfold weightedCut
      rw [Finset.mul_sum]
      calc ∑ u ∈ S i, (t (i + 1) - t i) * ∑ v ∈ (S i)ᶜ, w u v
          = ∑ u, if u ∈ S i then (t (i + 1) - t i) * ∑ v ∈ (S i)ᶜ, w u v else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        _ = ∑ u, ∑ v, if u ∈ S i ∧ v ∉ S i then (t (i + 1) - t i) * w u v else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu : u ∈ S i
            · simp only [hu, true_and, ↓reduceIte, Finset.mul_sum]
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun v _ => rfl
              ext v
              simp
            · simp [hu]
    calc ∑ i ∈ Finset.range K, (t (i + 1) - t i) * weightedCut w (S i)
        = ∑ i ∈ Finset.range K,
            ∑ u, ∑ v, if u ∈ S i ∧ v ∉ S i then (t (i + 1) - t i) * w u v else 0 :=
          Finset.sum_congr rfl hstep1
      _ = ∑ u, ∑ i ∈ Finset.range K,
            ∑ v, if u ∈ S i ∧ v ∉ S i then (t (i + 1) - t i) * w u v else 0 :=
          Finset.sum_comm
      _ = ∑ u, ∑ v, ∑ i ∈ Finset.range K,
            if u ∈ S i ∧ v ∉ S i then (t (i + 1) - t i) * w u v else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ u, ∑ v, w u v * max (a u - a v) 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          rw [hdiff_repr u v, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hmain_pos :
      h * ∑ u, weightedDeg w u * a u ≤ ∑ u, ∑ v, w u v * max (a u - a v) 0 := by
    rw [hvol_sum, Finset.mul_sum, ← hcut_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hiK : i < K := Finset.mem_range.mp hi
    have hi1 : i + 1 < L.length := by omega
    have hgap : 0 ≤ t (i + 1) - t i := sub_nonneg.mpr (le_of_lt (ht_strict (Nat.lt_succ_self i) hi1))
    have hti1_pos : 0 < t (i + 1) := by
      rw [← ht0]
      exact ht_strict (Nat.succ_pos i) hi1
    have hsub : S i ⊆ Finset.univ.filter (fun u => 0 < a u) := by
      intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      exact lt_of_lt_of_le hti1_pos (Finset.mem_filter.mp hu).2
    have hvol_le : weightedVol w (S i) ≤ weightedVol w (Finset.univ.filter (fun u => 0 < a u)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hdeg_nonneg u
    have hhalf : 2 * weightedVol w (S i) ≤ weightedVol w Finset.univ := by linarith
    have hci : h * weightedVol w (S i) ≤ weightedCut w (S i) := hcond' (S i) hhalf
    calc h * ((t (i + 1) - t i) * weightedVol w (S i))
        = (t (i + 1) - t i) * (h * weightedVol w (S i)) := by ring
      _ ≤ (t (i + 1) - t i) * weightedCut w (S i) := mul_le_mul_of_nonneg_left hci hgap
  have hsymm_max :
      ∑ u, ∑ v, w u v * max (a u - a v) 0 =
        (1 / 2) * ∑ u, ∑ v, w u v * |a u - a v| := by
    have hswap :
        ∑ u, ∑ v, w u v * max (a u - a v) 0 = ∑ u, ∑ v, w u v * max (a v - a u) 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [hw_symm v u]
    have htwice :
        2 * ∑ u, ∑ v, w u v * max (a u - a v) 0 = ∑ u, ∑ v, w u v * |a u - a v| := by
      calc 2 * ∑ u, ∑ v, w u v * max (a u - a v) 0
          = (∑ u, ∑ v, w u v * max (a u - a v) 0) +
              (∑ u, ∑ v, w u v * max (a v - a u) 0) := by
            rw [two_mul]
            congr 1
        _ = ∑ u, ∑ v, (w u v * max (a u - a v) 0 + w u v * max (a v - a u) 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => (Finset.sum_add_distrib).symm
        _ = ∑ u, ∑ v, w u v * |a u - a v| := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            have habs : max (a u - a v) 0 + max (a v - a u) 0 = |a u - a v| := by
              rcases le_total (a u) (a v) with hle | hle
              · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle),
                  abs_of_nonpos (sub_nonpos.mpr hle)]
                ring
              · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle),
                  abs_of_nonneg (sub_nonneg.mpr hle)]
                ring
            rw [← mul_add, habs]
    linarith
  linarith

/-- One-sided Cheeger inequality for a nonnegative function supported on at most half the volume. -/
private lemma cheeger_nonneg_support {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hw_symm : ∀ u v, w u v = w v u)
    (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (hcond : ∀ S : Finset V, 0 < weightedVol w S →
      2 * weightedVol w S ≤ weightedVol w Finset.univ →
      h * weightedVol w S ≤ weightedCut w S)
    (q : V → ℝ) (hq : ∀ u, 0 ≤ q u)
    (hsupp : 2 * weightedVol w (Finset.univ.filter (fun u => 0 < q u)) ≤
      weightedVol w Finset.univ) :
    h ^ 2 * ∑ u, weightedDeg w u * (q u) ^ 2 ≤
      ∑ u, ∑ v, w u v * (q u - q v) ^ 2 := by
  have hdeg_nonneg : ∀ u : V, 0 ≤ weightedDeg w u := fun u =>
    Finset.sum_nonneg fun v _ => hw_nonneg u v
  set Q : ℝ := ∑ u, weightedDeg w u * (q u) ^ 2
  set E : ℝ := ∑ u, ∑ v, w u v * (q u - q v) ^ 2
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun u _ => mul_nonneg (hdeg_nonneg u) (sq_nonneg _)
  have hE0 : 0 ≤ E :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (hw_nonneg u v) (sq_nonneg _)
  rcases eq_or_lt_of_le hQ0 with hQzero | hQpos
  · rw [← hQzero, mul_zero]
    exact hE0
  · have hsupp_sq :
        Finset.univ.filter (fun u => 0 < (q u) ^ 2) =
          Finset.univ.filter (fun u => 0 < q u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hpos
        rcases eq_or_lt_of_le (hq u) with h0 | hlt
        · exfalso
          rw [← h0] at hpos
          norm_num at hpos
        · exact hlt
      · intro hpos
        exact sq_pos_of_pos hpos
    have hcoarea :=
      coarea_inequality w hw_symm hw_nonneg hcond (fun u => (q u) ^ 2)
        (fun u => sq_nonneg _) (by rw [hsupp_sq]; exact hsupp)
    have h2Q :
        2 * h * Q ≤ ∑ u, ∑ v, w u v * |q u - q v| * (q u + q v) := by
      have hfactor :
          ∑ u, ∑ v, w u v * |(q u) ^ 2 - (q v) ^ 2| =
            ∑ u, ∑ v, w u v * |q u - q v| * (q u + q v) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        have hdiff : (q u) ^ 2 - (q v) ^ 2 = (q u - q v) * (q u + q v) := by ring
        have hsum_nonneg : 0 ≤ q u + q v := by linarith [hq u, hq v]
        rw [hdiff, abs_mul, abs_of_nonneg hsum_nonneg, mul_assoc]
      linarith
    have hcs_prod :
        (∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
          (Real.sqrt (w p.1 p.2) * |q p.1 - q p.2|) *
            (Real.sqrt (w p.1 p.2) * (q p.1 + q p.2))) ^ 2 ≤
          (∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
            (Real.sqrt (w p.1 p.2) * |q p.1 - q p.2|) ^ 2) *
          (∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
            (Real.sqrt (w p.1 p.2) * (q p.1 + q p.2)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hcs_lhs :
        ∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
          (Real.sqrt (w p.1 p.2) * |q p.1 - q p.2|) *
            (Real.sqrt (w p.1 p.2) * (q p.1 + q p.2)) =
          ∑ u, ∑ v, w u v * |q u - q v| * (q u + q v) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      calc (Real.sqrt (w u v) * |q u - q v|) * (Real.sqrt (w u v) * (q u + q v))
          = (Real.sqrt (w u v) * Real.sqrt (w u v)) * |q u - q v| * (q u + q v) := by ring
        _ = w u v * |q u - q v| * (q u + q v) := by rw [Real.mul_self_sqrt (hw_nonneg u v)]
    have hcs_rhs1 :
        ∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
          (Real.sqrt (w p.1 p.2) * |q p.1 - q p.2|) ^ 2 = E := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw_nonneg u v), sq_abs]
    have hcs_rhs2 :
        ∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
          (Real.sqrt (w p.1 p.2) * (q p.1 + q p.2)) ^ 2 ≤ 4 * Q := by
      rw [Finset.sum_product]
      calc ∑ u, ∑ v, (Real.sqrt (w u v) * (q u + q v)) ^ 2
          = ∑ u, ∑ v, w u v * (q u + q v) ^ 2 := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [mul_pow, Real.sq_sqrt (hw_nonneg u v)]
        _ ≤ ∑ u, ∑ v, w u v * (2 * ((q u) ^ 2 + (q v) ^ 2)) := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg u v)
            nlinarith [sq_nonneg (q u - q v)]
        _ = 2 * (∑ u, ∑ v, w u v * (q u) ^ 2) + 2 * (∑ u, ∑ v, w u v * (q v) ^ 2) := by
            have hexp : ∀ u v : V,
                w u v * (2 * ((q u) ^ 2 + (q v) ^ 2)) =
                  2 * (w u v * (q u) ^ 2) + 2 * (w u v * (q v) ^ 2) := fun u v => by ring
            simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 4 * Q := by
            have h1 : ∑ u, ∑ v, w u v * (q u) ^ 2 = Q := by
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_mul]
            have h2 : ∑ u, ∑ v, w u v * (q v) ^ 2 = Q := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v _ => ?_
              have hsym : ∑ u, w u v * (q v) ^ 2 = (∑ u, w v u) * (q v) ^ 2 := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun u _ => by rw [hw_symm u v]
              exact hsym
            rw [h1, h2]
            ring
    have hsq_bound : (2 * h * Q) ^ 2 ≤ E * (4 * Q) := by
      have hnonneg : 0 ≤ 2 * h * Q := by positivity
      calc (2 * h * Q) ^ 2
          ≤ (∑ u, ∑ v, w u v * |q u - q v| * (q u + q v)) ^ 2 :=
            pow_le_pow_left₀ hnonneg h2Q 2
        _ ≤ E * (∑ p ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
              (Real.sqrt (w p.1 p.2) * (q p.1 + q p.2)) ^ 2) := by
            rwa [hcs_lhs, hcs_rhs1] at hcs_prod
        _ ≤ E * (4 * Q) := mul_le_mul_of_nonneg_left hcs_rhs2 hE0
    have h4Q_pos : 0 < 4 * Q := by linarith
    have hmul : (h ^ 2 * Q) * (4 * Q) ≤ E * (4 * Q) := by linarith
    exact le_of_mul_le_mul_right hmul h4Q_pos

/-- Degree-weighted Cheeger's inequality (External E8): if every vertex set `S` with positive
volume at most half the total volume has conductance at least `h`, then every weighted-mean-zero
function `f` has normalized Dirichlet energy at least `h² / 2`. -/
theorem cheeger_inequality {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → V → ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hw_symm : ∀ u v, w u v = w v u)
    (hw_nonneg : ∀ u v, 0 ≤ w u v)
    (hcond : ∀ S : Finset V, 0 < weightedVol w S →
      2 * weightedVol w S ≤ weightedVol w Finset.univ →
      h * weightedVol w S ≤ weightedCut w S)
    (f : V → ℝ) (hf_mean : ∑ u, weightedDeg w u * f u = 0) :
    (h ^ 2 / 2) * ∑ u, weightedDeg w u * (f u) ^ 2 ≤
      (1 / 2) * ∑ u, ∑ v, w u v * (f u - f v) ^ 2 := by
  have hdeg_nonneg : ∀ u : V, 0 ≤ weightedDeg w u := fun u =>
    Finset.sum_nonneg fun v _ => hw_nonneg u v
  obtain ⟨m, hm_gt, hm_lt⟩ := exists_weighted_median (weightedDeg w) f hdeg_nonneg
  let g : V → ℝ := fun u => f u - m
  let gp : V → ℝ := fun u => max (g u) 0
  let gm : V → ℝ := fun u => max (-g u) 0
  have hsupp_p :
      2 * weightedVol w (Finset.univ.filter (fun u => 0 < gp u)) ≤
        weightedVol w Finset.univ := by
    have hfilt :
        Finset.univ.filter (fun u => 0 < gp u) = Finset.univ.filter (fun u => m < f u) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gp, g, lt_max_iff, lt_self_iff_false,
        or_false, sub_pos]
    rw [hfilt]
    exact hm_gt
  have hsupp_m :
      2 * weightedVol w (Finset.univ.filter (fun u => 0 < gm u)) ≤
        weightedVol w Finset.univ := by
    have hfilt :
        Finset.univ.filter (fun u => 0 < gm u) = Finset.univ.filter (fun u => f u < m) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gm, g, lt_max_iff, lt_self_iff_false,
        or_false, neg_sub, sub_pos]
    rw [hfilt]
    exact hm_lt
  have hcheeg_p :=
    cheeger_nonneg_support w hh hw_symm hw_nonneg hcond gp (fun u => le_max_right _ _) hsupp_p
  have hcheeg_m :=
    cheeger_nonneg_support w hh hw_symm hw_nonneg hcond gm (fun u => le_max_right _ _) hsupp_m
  have horth :
      ∑ u, weightedDeg w u * (f u) ^ 2 ≤
        ∑ u, weightedDeg w u * (gp u) ^ 2 + ∑ u, weightedDeg w u * (gm u) ^ 2 := by
    have hsplit : ∀ u : V, (g u) ^ 2 = (gp u) ^ 2 + (gm u) ^ 2 := by
      intro u
      rcases le_total (g u) 0 with hle | hle
      · simp only [gp, gm, max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]
        ring
      · simp only [gp, gm, max_eq_left hle, max_eq_right (neg_nonpos.mpr hle)]
        ring
    have hg_eq :
        ∑ u, weightedDeg w u * (g u) ^ 2 =
          ∑ u, weightedDeg w u * (f u) ^ 2 + m ^ 2 * ∑ u, weightedDeg w u := by
      have hexp : ∀ u : V,
          weightedDeg w u * (g u) ^ 2 =
            weightedDeg w u * (f u) ^ 2 - 2 * m * (weightedDeg w u * f u) +
              m ^ 2 * weightedDeg w u := fun u => by simp only [g]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hf_mean]
      ring
    have hsum_split :
        ∑ u, weightedDeg w u * (g u) ^ 2 =
          ∑ u, weightedDeg w u * (gp u) ^ 2 + ∑ u, weightedDeg w u * (gm u) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by rw [← mul_add, hsplit u]
    have hvol0 : 0 ≤ m ^ 2 * ∑ u, weightedDeg w u :=
      mul_nonneg (sq_nonneg m) (Finset.sum_nonneg fun u _ => hdeg_nonneg u)
    linarith
  have henergy :
      (∑ u, ∑ v, w u v * (gp u - gp v) ^ 2) + (∑ u, ∑ v, w u v * (gm u - gm v) ^ 2) ≤
        ∑ u, ∑ v, w u v * (f u - f v) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg u v)
    have hfg : f u - f v = g u - g v := by simp only [g]; ring
    rw [hfg]
    have hpt : (gp u - gp v) ^ 2 + (gm u - gm v) ^ 2 ≤ (g u - g v) ^ 2 := by
      rcases le_total (g u) 0 with hu | hu <;> rcases le_total (g v) 0 with hv | hv
      · simp only [gp, gm, max_eq_right hu, max_eq_right hv,
          max_eq_left (neg_nonneg.mpr hu), max_eq_left (neg_nonneg.mpr hv)]
        nlinarith
      · simp only [gp, gm, max_eq_right hu, max_eq_left hv,
          max_eq_left (neg_nonneg.mpr hu), max_eq_right (neg_nonpos.mpr hv)]
        nlinarith
      · simp only [gp, gm, max_eq_left hu, max_eq_right hv,
          max_eq_right (neg_nonpos.mpr hu), max_eq_left (neg_nonneg.mpr hv)]
        nlinarith
      · simp only [gp, gm, max_eq_left hu, max_eq_left hv,
          max_eq_right (neg_nonpos.mpr hu), max_eq_right (neg_nonpos.mpr hv)]
        nlinarith
    exact hpt
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have hmul :
      h ^ 2 * ∑ u, weightedDeg w u * (f u) ^ 2 ≤
        h ^ 2 * (∑ u, weightedDeg w u * (gp u) ^ 2 + ∑ u, weightedDeg w u * (gm u) ^ 2) :=
    mul_le_mul_of_nonneg_left horth hh2
  linarith

/-! ## Section 3: Bilu-Linial Converse Expander Mixing Lemma (External E7 / Lemma 5.4) -/

/-- For a zero-diagonal matrix satisfying a cut-discrepancy bound on disjoint pairs, the diagonal
block sum over any subset `S` satisfies `|∑ x ∈ S, ∑ y ∈ S, A x y| ≤ 2 * α * |S|`. -/
theorem discrepancy_diag {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hA_diag : ∀ u, A u u = 0)
    (hdisc : ∀ S T : Finset V, Disjoint S T →
      |∑ u ∈ S, ∑ v ∈ T, A u v| ≤ α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)))
    (S : Finset V) :
    |∑ u ∈ S, ∑ v ∈ S, A u v| ≤ 2 * α * (S.card : ℝ) := by
  by_cases hcard : S.card < 2
  · have hzero : ∑ u ∈ S, ∑ v ∈ S, A u v = 0 := by
      refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
      have huv : u = v := by
        by_contra hne
        have hsub : ({u, v} : Finset V) ⊆ S := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have h2 : 2 ≤ S.card := by
          calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
            _ ≤ S.card := Finset.card_le_card hsub
        omega
      rw [huv, hA_diag]
    rw [hzero, abs_zero]
    positivity
  · have hcard2 : 2 ≤ S.card := Nat.le_of_not_lt hcard
    have hcount : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        ((S.powerset.filter fun U => u ∈ U ∧ v ∉ U).card : ℝ) =
          (2 : ℝ) ^ (S.card - 2) := by
      intro u hu v hv huv
      let W : Finset V := (S.erase u).erase v
      have hcardW : W.card = S.card - 2 := by
        have hv_mem : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
        rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu]
        omega
      have hbij :
          (S.powerset.filter fun U => u ∈ U ∧ v ∉ U).card = W.powerset.card := by
        refine Finset.card_bij (fun U _ => U.erase u) ?_ ?_ ?_
        · intro U hU
          simp only [Finset.mem_filter, Finset.mem_powerset] at hU
          refine Finset.mem_powerset.mpr fun z hz => ?_
          have hzu : z ≠ u := (Finset.mem_erase.mp hz).1
          have hzU : z ∈ U := (Finset.mem_erase.mp hz).2
          have hzv : z ≠ v := fun heq => hU.2.2 (heq ▸ hzU)
          exact Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hU.1 hzU⟩⟩
        · intro U₁ hU₁ U₂ hU₂ heq
          have hu₁ : u ∈ U₁ := (Finset.mem_filter.mp hU₁).2.1
          have hu₂ : u ∈ U₂ := (Finset.mem_filter.mp hU₂).2.1
          calc U₁ = insert u (U₁.erase u) := (Finset.insert_erase hu₁).symm
            _ = insert u (U₂.erase u) := by rw [heq]
            _ = U₂ := Finset.insert_erase hu₂
        · intro U hU
          have hUW : U ⊆ W := Finset.mem_powerset.mp hU
          refine ⟨insert u U, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
              Finset.mem_insert_self u U, ?_⟩
            · intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hzU
              · exact hu
              · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hUW hzU))
            · intro hv_in
              rcases Finset.mem_insert.mp hv_in with heq | hvU
              · exact huv heq.symm
              · exact (Finset.mem_erase.mp (hUW hvU)).1 rfl
          · have hu_not : u ∉ U := fun huU =>
              (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hUW huU))).1 rfl
            exact Finset.erase_insert hu_not
      rw [hbij, Finset.card_powerset, hcardW]
      norm_cast
    have hid :
        ∑ U ∈ S.powerset, ∑ u ∈ U, ∑ v ∈ S \ U, A u v =
          (2 : ℝ) ^ (S.card - 2) * ∑ u ∈ S, ∑ v ∈ S, A u v := by
      have hstep : ∀ U ∈ S.powerset,
          ∑ u ∈ U, ∑ v ∈ S \ U, A u v =
            ∑ u ∈ S, ∑ v ∈ S, if u ∈ U ∧ v ∉ U then A u v else 0 := by
        intro U hU
        have hUS : U ⊆ S := Finset.mem_powerset.mp hU
        calc ∑ u ∈ U, ∑ v ∈ S \ U, A u v
            = ∑ u ∈ S, if u ∈ U then ∑ v ∈ S \ U, A u v else 0 := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hUS]
          _ = ∑ u ∈ S, ∑ v ∈ S, if u ∈ U ∧ v ∉ U then A u v else 0 := by
              refine Finset.sum_congr rfl fun u _ => ?_
              by_cases hu : u ∈ U
              · simp only [hu, true_and, ↓reduceIte]
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun v _ => rfl
                ext v
                simp
              · simp [hu]
      calc ∑ U ∈ S.powerset, ∑ u ∈ U, ∑ v ∈ S \ U, A u v
          = ∑ U ∈ S.powerset, ∑ u ∈ S, ∑ v ∈ S, if u ∈ U ∧ v ∉ U then A u v else 0 :=
            Finset.sum_congr rfl hstep
        _ = ∑ u ∈ S, ∑ U ∈ S.powerset, ∑ v ∈ S, if u ∈ U ∧ v ∉ U then A u v else 0 :=
            Finset.sum_comm
        _ = ∑ u ∈ S, ∑ v ∈ S, ∑ U ∈ S.powerset, if u ∈ U ∧ v ∉ U then A u v else 0 := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ u ∈ S, ∑ v ∈ S, (2 : ℝ) ^ (S.card - 2) * A u v := by
            refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
            by_cases huv : u = v
            · subst huv
              simp [hA_diag]
            · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount u hu v hv huv]
        _ = (2 : ℝ) ^ (S.card - 2) * ∑ u ∈ S, ∑ v ∈ S, A u v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    have hbound :
        |∑ U ∈ S.powerset, ∑ u ∈ U, ∑ v ∈ S \ U, A u v| ≤
          (2 : ℝ) ^ S.card * (α * (S.card : ℝ) / 2) := by
      calc |∑ U ∈ S.powerset, ∑ u ∈ U, ∑ v ∈ S \ U, A u v|
          ≤ ∑ U ∈ S.powerset, |∑ u ∈ U, ∑ v ∈ S \ U, A u v| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ U ∈ S.powerset, (α * (S.card : ℝ) / 2) := by
            refine Finset.sum_le_sum fun U hU => ?_
            have hUS : U ⊆ S := Finset.mem_powerset.mp hU
            have hdisj : Disjoint U (S \ U) := Finset.disjoint_sdiff
            have hle := hdisc U (S \ U) hdisj
            have hcard_add : (U.card : ℝ) + ((S \ U).card : ℝ) = (S.card : ℝ) := by
              have hnat : U.card + (S \ U).card = S.card := by
                rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card hUS]
              exact_mod_cast hnat
            have hamgm :
                Real.sqrt ((U.card : ℝ) * ((S \ U).card : ℝ)) ≤ (S.card : ℝ) / 2 := by
              have hsq :
                  Real.sqrt ((U.card : ℝ) * ((S \ U).card : ℝ)) ^ 2 ≤ ((S.card : ℝ) / 2) ^ 2 := by
                rw [Real.sq_sqrt (by positivity)]
                nlinarith [sq_nonneg ((U.card : ℝ) - ((S \ U).card : ℝ))]
              nlinarith [Real.sqrt_nonneg ((U.card : ℝ) * ((S \ U).card : ℝ)),
                show (0 : ℝ) ≤ (S.card : ℝ) / 2 by positivity]
            calc |∑ u ∈ U, ∑ v ∈ S \ U, A u v|
                ≤ α * Real.sqrt ((U.card : ℝ) * ((S \ U).card : ℝ)) := hle
              _ ≤ α * ((S.card : ℝ) / 2) := mul_le_mul_of_nonneg_left hamgm hα
              _ = α * (S.card : ℝ) / 2 := by ring
        _ = (2 : ℝ) ^ S.card * (α * (S.card : ℝ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]
            norm_cast
    rw [hid, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (S.card - 2))] at hbound
    have hpow : (2 : ℝ) ^ S.card = (2 : ℝ) ^ (S.card - 2) * 4 := by
      have hexp : S.card = (S.card - 2) + 2 := by omega
      conv_lhs => rw [hexp, pow_add]
      norm_num
    rw [hpow] at hbound
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (S.card - 2) := by positivity
    nlinarith

/-- Discrepancy bound extended from disjoint pairs `(S, T)` to arbitrary pairs `(S, T)`. -/
theorem discrepancy_all {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hA_diag : ∀ u, A u u = 0)
    (hdisc : ∀ S T : Finset V, Disjoint S T →
      |∑ u ∈ S, ∑ v ∈ T, A u v| ≤ α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)))
    (S T : Finset V) :
    |∑ u ∈ S, ∑ v ∈ T, A u v| ≤ 4 * α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  let I : Finset V := S ∩ T
  let S' : Finset V := S \ T
  let T' : Finset V := T \ S
  have hS_union : I ∪ S' = S := by
    ext x
    simp only [I, S', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hS_disj : Disjoint I S' :=
    Finset.disjoint_left.mpr fun x hxI hxS' =>
      (Finset.mem_sdiff.mp hxS').2 (Finset.mem_inter.mp hxI).2
  have hT_union : I ∪ T' = T := by
    ext x
    simp only [I, T', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hT_disj : Disjoint I T' :=
    Finset.disjoint_left.mpr fun x hxI hxT' =>
      (Finset.mem_sdiff.mp hxT').2 (Finset.mem_inter.mp hxI).1
  have hdecomp :
      ∑ u ∈ S, ∑ v ∈ T, A u v =
        (∑ u ∈ I, ∑ v ∈ I, A u v) +
        (∑ u ∈ I, ∑ v ∈ T', A u v) +
        (∑ u ∈ S', ∑ v ∈ T, A u v) := by
    conv_lhs => rw [← hS_union, Finset.sum_union hS_disj]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← hT_union, Finset.sum_union hT_disj]
  have hI_S : (I.card : ℝ) ≤ (S.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)
  have hI_T : (I.card : ℝ) ≤ (T.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  have hS'_S : (S'.card : ℝ) ≤ (S.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
  have hT'_T : (T'.card : ℝ) ≤ (T.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
  have h1 : |∑ u ∈ I, ∑ v ∈ I, A u v| ≤ 2 * α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
    have hd := discrepancy_diag A hα hA_diag hdisc I
    have hsq : (I.card : ℝ) ≤ Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg I.card)]
      refine Real.sqrt_le_sqrt ?_
      rw [sq]
      exact mul_le_mul hI_S hI_T (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    calc |∑ u ∈ I, ∑ v ∈ I, A u v|
        ≤ 2 * α * (I.card : ℝ) := hd
      _ ≤ 2 * α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq (by linarith)
  have h2 : |∑ u ∈ I, ∑ v ∈ T', A u v| ≤ α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
    calc |∑ u ∈ I, ∑ v ∈ T', A u v|
        ≤ α * Real.sqrt ((I.card : ℝ) * (T'.card : ℝ)) := hdisc I T' hT_disj
      _ ≤ α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hα
          exact mul_le_mul hI_S hT'_T (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h3 : |∑ u ∈ S', ∑ v ∈ T, A u v| ≤ α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
    have hdisj : Disjoint S' T := Finset.sdiff_disjoint
    calc |∑ u ∈ S', ∑ v ∈ T, A u v|
        ≤ α * Real.sqrt ((S'.card : ℝ) * (T.card : ℝ)) := hdisc S' T hdisj
      _ ≤ α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hα
          exact mul_le_mul hS'_S le_rfl (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hdecomp]
  calc |(∑ u ∈ I, ∑ v ∈ I, A u v) + (∑ u ∈ I, ∑ v ∈ T', A u v) + (∑ u ∈ S', ∑ v ∈ T, A u v)|
      ≤ |(∑ u ∈ I, ∑ v ∈ I, A u v) + (∑ u ∈ I, ∑ v ∈ T', A u v)| +
          |∑ u ∈ S', ∑ v ∈ T, A u v| := abs_add_le _ _
    _ ≤ |∑ u ∈ I, ∑ v ∈ I, A u v| + |∑ u ∈ I, ∑ v ∈ T', A u v| +
          |∑ u ∈ S', ∑ v ∈ T, A u v| := by linarith [abs_add_le (∑ u ∈ I, ∑ v ∈ I, A u v) (∑ u ∈ I, ∑ v ∈ T', A u v)]
    _ ≤ 4 * α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by linarith

/-- Geometric series upper bound over `Finset.Ico a b`. -/
private lemma sum_Ico_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (a b : ℕ) :
    ∑ k ∈ Finset.Ico a b, r ^ k ≤ r ^ a / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  by_cases hab : a ≤ b
  · have hid : (1 - r) * ∑ k ∈ Finset.Ico a b, r ^ k = r ^ a - r ^ b := by
      induction b with
      | zero =>
        have ha : a = 0 := Nat.eq_zero_of_le_zero hab
        subst ha
        simp
      | succ b ih =>
        by_cases h : a ≤ b
        · rw [Finset.sum_Ico_succ_top h, mul_add, ih h]
          ring
        · have ha : a = b + 1 := by omega
          subst ha
          simp
    have hle : (1 - r) * ∑ k ∈ Finset.Ico a b, r ^ k ≤ r ^ a := by
      rw [hid]
      linarith [pow_nonneg hr0 b]
    exact (le_div_iff₀' h1r).mpr hle
  · have hemp : Finset.Ico a b = ∅ := Finset.Ico_eq_empty_of_le (Nat.le_of_not_ge hab)
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hr0 a) (le_of_lt h1r)

/-- Binary expansion of a natural number `N < 2 ^ M`. -/
private lemma nat_eq_sum_testBit (M : ℕ) :
    ∀ N < 2 ^ M, N = ∑ i ∈ Finset.range M, if N.testBit i then 2 ^ i else 0 := by
  induction M with
  | zero =>
    intro N hN
    have h0 : N = 0 := by omega
    subst h0
    simp
  | succ M ih =>
    intro N hN
    have hdiv : N / 2 < 2 ^ M := by
      have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [pow_succ']
      omega
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ i ∈ Finset.range M, (if N.testBit (i + 1) then 2 ^ (i + 1) else 0) =
          2 * ∑ i ∈ Finset.range M, if (N / 2).testBit i then 2 ^ i else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    rw [hshift, ← ih (N / 2) hdiv, pow_zero]
    have hbit0 : (if N.testBit 0 then 1 else 0) = N % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod <;> simp [hmod]
    rw [hbit0]
    omega

/-- Dyadic bit expansion of `⌊t * 2 ^ M⌋ / 2 ^ M` for `t ∈ [0, 1]`. -/
private lemma dyadic_expansion_real {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (M : ℕ) :
    let N := Nat.floor (t * (2 : ℝ) ^ M)
    let approx := ∑ j ∈ Finset.range (M + 1), if N.testBit (M - j) then (1 / 2 : ℝ) ^ j else 0
    approx = (N : ℝ) / (2 : ℝ) ^ M ∧
      0 ≤ approx ∧ approx ≤ t ∧ t - approx ≤ (1 / 2 : ℝ) ^ M ∧
      (∑ j ∈ Finset.range (M + 1), if N.testBit (M - j) then (1 / 4 : ℝ) ^ j else 0) ≤
        (4 / 3 : ℝ) * t ^ 2 := by
  intro N approx
  have hN_le : N ≤ 2 ^ M := by
    refine Nat.floor_le_of_le ?_
    have : t * (2 : ℝ) ^ M ≤ 1 * (2 : ℝ) ^ M :=
      mul_le_mul_of_nonneg_right ht1 (by positivity)
    simpa using this
  have hN_lt : N < 2 ^ (M + 1) := by
    have : 2 ^ M < 2 ^ (M + 1) := by
      rw [pow_succ']
      have : 0 < 2 ^ M := by positivity
      omega
    omega
  have happrox_eq : approx = (N : ℝ) / (2 : ℝ) ^ M := by
    have hnat := nat_eq_sum_testBit (M + 1) N hN_lt
    have hreal : (N : ℝ) = ∑ i ∈ Finset.range (M + 1), if N.testBit i then (2 : ℝ) ^ i else 0 := by
      exact_mod_cast hnat
    have hdiv :
        (N : ℝ) / (2 : ℝ) ^ M =
          ∑ i ∈ Finset.range (M + 1), if N.testBit i then (1 / 2 : ℝ) ^ (M - i) else 0 := by
      rw [hreal, Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      split_ifs
      · rw [one_div, inv_pow, div_eq_iff (by positivity : (2 : ℝ) ^ M ≠ 0)]
        have hsum : (2 : ℝ) ^ (M - i) * (2 : ℝ) ^ i = (2 : ℝ) ^ M := by
          rw [← pow_add, Nat.sub_add_cancel hiM]
        rw [← hsum, inv_mul_cancel_left₀ (by positivity)]
      · simp
    rw [hdiv]
    have hrefl :=
      Finset.sum_range_reflect
        (fun i => if N.testBit i then (1 / 2 : ℝ) ^ (M - i) else 0) (M + 1)
    rw [← hrefl]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : M + 1 - 1 - j = M - j := by omega
    have hsub2 : M - (M - j) = j := by omega
    rw [hsub1, hsub2]
  have happrox0 : 0 ≤ approx := by
    rw [happrox_eq]
    positivity
  have happrox_le : approx ≤ t := by
    rw [happrox_eq, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)]
    exact Nat.floor_le (by positivity)
  have hrem : t - approx ≤ (1 / 2 : ℝ) ^ M := by
    rw [happrox_eq, one_div, inv_pow]
    have hlt : t * (2 : ℝ) ^ M < (N : ℝ) + 1 := Nat.lt_floor_add_one (t * (2 : ℝ) ^ M)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    rw [sub_le_iff_le_add]
    have hdiv_lt : t < (N : ℝ) / (2 : ℝ) ^ M + 1 / (2 : ℝ) ^ M := by
      rw [← add_div, lt_div_iff₀ hpos]
      exact hlt
    linarith [show ((2 : ℝ) ^ M)⁻¹ = 1 / (2 : ℝ) ^ M from one_div ((2 : ℝ) ^ M) |>.symm]
  have hl2 :
      (∑ j ∈ Finset.range (M + 1), if N.testBit (M - j) then (1 / 4 : ℝ) ^ j else 0) ≤
        (4 / 3 : ℝ) * t ^ 2 := by
    let B : Finset ℕ := (Finset.range (M + 1)).filter fun j => N.testBit (M - j) = true
    rw [← Finset.sum_filter]
    change ∑ j ∈ B, (1 / 4 : ℝ) ^ j ≤ (4 / 3 : ℝ) * t ^ 2
    by_cases hB : B.Nonempty
    · let j₀ : ℕ := B.min' hB
      have hj₀_mem : j₀ ∈ B := Finset.min'_mem B hB
      have hj₀_range : j₀ ∈ Finset.range (M + 1) := (Finset.mem_filter.mp hj₀_mem).1
      have hj₀_bit : N.testBit (M - j₀) = true := (Finset.mem_filter.mp hj₀_mem).2
      have hterm_le : (1 / 2 : ℝ) ^ j₀ ≤ approx := by
        have hle :=
          Finset.single_le_sum
            (f := fun j => if N.testBit (M - j) then (1 / 2 : ℝ) ^ j else 0)
            (fun j _ => by split_ifs <;> positivity) hj₀_range
        simp only [hj₀_bit, ↓reduceIte] at hle
        exact hle
      have hpow4_le : (1 / 4 : ℝ) ^ j₀ ≤ t ^ 2 := by
        have h1 : (1 / 2 : ℝ) ^ j₀ ≤ t := le_trans hterm_le happrox_le
        have hsq : ((1 / 2 : ℝ) ^ j₀) ^ 2 ≤ t ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        calc (1 / 4 : ℝ) ^ j₀ = ((1 / 2 : ℝ) ^ 2) ^ j₀ := by norm_num
          _ = ((1 / 2 : ℝ) ^ j₀) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
          _ ≤ t ^ 2 := hsq
      have hsub : B ⊆ Finset.Ico j₀ (M + 1) := by
        intro j hj
        refine Finset.mem_Ico.mpr ⟨Finset.min'_le B j hj, ?_⟩
        exact Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hsum_le :
          ∑ j ∈ B, (1 / 4 : ℝ) ^ j ≤ ∑ j ∈ Finset.Ico j₀ (M + 1), (1 / 4 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
      have hgeom :
          ∑ j ∈ Finset.Ico j₀ (M + 1), (1 / 4 : ℝ) ^ j ≤ (1 / 4 : ℝ) ^ j₀ / (1 - 1 / 4 : ℝ) :=
        sum_Ico_pow_le (by norm_num) (by norm_num) j₀ (M + 1)
      calc ∑ j ∈ B, (1 / 4 : ℝ) ^ j
          ≤ (1 / 4 : ℝ) ^ j₀ / (1 - 1 / 4 : ℝ) := le_trans hsum_le hgeom
        _ = (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ j₀ := by ring
        _ ≤ (4 / 3 : ℝ) * t ^ 2 := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      rw [hB, Finset.sum_empty]
      positivity
  exact ⟨happrox_eq, happrox0, happrox_le, hrem, hl2⟩

/-- Decomposition of a square double sum over `0..M` into band (`|j - k| ≤ K`) and two tails. -/
private lemma bilu_linial_split_sum (F : ℕ → ℕ → ℝ) (M K : ℕ) :
    ∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1), F j k =
      (∑ j ∈ Finset.range (M + 1),
        ∑ k ∈ (Finset.range (M + 1)).filter (fun k => j ≤ k + K ∧ k ≤ j + K), F j k) +
      (∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico (j + K + 1) (M + 1), F j k) +
      (∑ k ∈ Finset.range (M + 1), ∑ j ∈ Finset.Ico (k + K + 1) (M + 1), F j k) := by
  let I : Finset ℕ := Finset.range (M + 1)
  have hinner : ∀ j ∈ I,
      ∑ k ∈ I, F j k =
        (∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), F j k) +
        (∑ k ∈ Finset.Ico (j + K + 1) (M + 1), F j k) +
        (∑ k ∈ I.filter (fun k => k + K + 1 ≤ j), F j k) := by
    intro j _
    have h1 :
        ∑ k ∈ I, F j k =
          (∑ k ∈ I.filter (fun k => k ≤ j + K), F j k) +
          (∑ k ∈ I.filter (fun k => ¬ k ≤ j + K), F j k) :=
      (Finset.sum_filter_add_sum_filter_not I (fun k => k ≤ j + K) (F j)).symm
    have h2 :
        ∑ k ∈ I.filter (fun k => k ≤ j + K), F j k =
          (∑ k ∈ (I.filter (fun k => k ≤ j + K)).filter (fun k => j ≤ k + K), F j k) +
          (∑ k ∈ (I.filter (fun k => k ≤ j + K)).filter (fun k => ¬ j ≤ k + K), F j k) :=
      (Finset.sum_filter_add_sum_filter_not _ (fun k => j ≤ k + K) (F j)).symm
    have hf_close :
        (I.filter (fun k => k ≤ j + K)).filter (fun k => j ≤ k + K) =
          I.filter (fun k => j ≤ k + K ∧ k ≤ j + K) := by
      ext k
      simp only [Finset.mem_filter]
      tauto
    have hf_right :
        I.filter (fun k => ¬ k ≤ j + K) = Finset.Ico (j + K + 1) (M + 1) := by
      ext k
      simp only [I, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    have hf_left :
        (I.filter (fun k => k ≤ j + K)).filter (fun k => ¬ j ≤ k + K) =
          I.filter (fun k => k + K + 1 ≤ j) := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hkI, _⟩, hnot⟩
        exact ⟨hkI, by omega⟩
      · rintro ⟨hkI, hlt⟩
        exact ⟨⟨hkI, by omega⟩, by omega⟩
    rw [h1, h2, hf_close, hf_right, hf_left]
    ring
  have hswap_left :
      ∑ j ∈ I, ∑ k ∈ I.filter (fun k => k + K + 1 ≤ j), F j k =
        ∑ k ∈ I, ∑ j ∈ Finset.Ico (k + K + 1) (M + 1), F j k := by
    calc ∑ j ∈ I, ∑ k ∈ I.filter (fun k => k + K + 1 ≤ j), F j k
        = ∑ j ∈ I, ∑ k ∈ I, if k + K + 1 ≤ j then F j k else 0 := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
      _ = ∑ k ∈ I, ∑ j ∈ I, if k + K + 1 ≤ j then F j k else 0 := Finset.sum_comm
      _ = ∑ k ∈ I, ∑ j ∈ Finset.Ico (k + K + 1) (M + 1), F j k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun j _ => rfl
          ext j
          simp only [I, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          omega
  calc ∑ j ∈ I, ∑ k ∈ I, F j k
      = ∑ j ∈ I,
          ((∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), F j k) +
            (∑ k ∈ Finset.Ico (j + K + 1) (M + 1), F j k) +
            (∑ k ∈ I.filter (fun k => k + K + 1 ≤ j), F j k)) :=
        Finset.sum_congr rfl hinner
    _ = (∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), F j k) +
        (∑ j ∈ I, ∑ k ∈ Finset.Ico (j + K + 1) (M + 1), F j k) +
        (∑ j ∈ I, ∑ k ∈ I.filter (fun k => k + K + 1 ≤ j), F j k) := by
        simp_rw [Finset.sum_add_distrib]
    _ = _ := by rw [hswap_left]

/-- Close-pairs (`|j - k| ≤ K`) bound in the Bilu-Linial dyadic expansion. -/
private lemma bilu_linial_close_bound {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) {α : ℝ} (hα : 0 < α)
    (hA_diag : ∀ u, A u u = 0)
    (hdisc : ∀ S T : Finset V, Disjoint S T →
      |∑ u ∈ S, ∑ v ∈ T, A u v| ≤ α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)))
    (M K : ℕ) (S T : ℕ → Finset V)
    (hS_l2 : ∑ j ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ j * ((S j).card : ℝ) ≤ 4 / 3)
    (hT_l2 : ∑ k ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ k * ((T k).card : ℝ) ≤ 4 / 3) :
    |∑ j ∈ Finset.range (M + 1),
      ∑ k ∈ (Finset.range (M + 1)).filter (fun k => j ≤ k + K ∧ k ≤ j + K),
        ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * ∑ x ∈ S j, ∑ y ∈ T k, A x y)| ≤
      (16 / 3 : ℝ) * (2 * (K : ℝ) + 1) * α := by
  let I : Finset ℕ := Finset.range (M + 1)
  let F : ℕ → ℕ → ℝ := fun j k =>
    (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * ∑ x ∈ S j, ∑ y ∈ T k, A x y
  let p : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j * Real.sqrt ((S j).card : ℝ)
  let q : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k * Real.sqrt ((T k).card : ℝ)
  have hp_sq : ∀ j, (p j) ^ 2 = (1 / 4 : ℝ) ^ j * ((S j).card : ℝ) := fun j => by
    simp only [p, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    congr 1
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hq_sq : ∀ k, (q k) ^ 2 = (1 / 4 : ℝ) ^ k * ((T k).card : ℝ) := fun k => by
    simp only [q, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    congr 1
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hterm_le : ∀ j k, |F j k| ≤ 4 * α * (p j * q k) := by
    intro j k
    have hda := discrepancy_all A (le_of_lt hα) hA_diag hdisc (S j) (T k)
    have hF :
        |F j k| = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * |∑ x ∈ S j, ∑ y ∈ T k, A x y| := by
      simp only [F, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ j),
        abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k)]
    rw [hF]
    have hsqrt :
        Real.sqrt (((S j).card : ℝ) * ((T k).card : ℝ)) =
          Real.sqrt ((S j).card : ℝ) * Real.sqrt ((T k).card : ℝ) :=
      Real.sqrt_mul (Nat.cast_nonneg _) _
    calc (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * |∑ x ∈ S j, ∑ y ∈ T k, A x y|
        ≤ (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k *
            (4 * α * Real.sqrt (((S j).card : ℝ) * ((T k).card : ℝ))) :=
          mul_le_mul_of_nonneg_left hda (by positivity)
      _ = 4 * α * (p j * q k) := by rw [hsqrt]; simp only [p, q]; ring
  have hcard_band : ∀ n : ℕ,
      ((I.filter (fun m => n ≤ m + K ∧ m ≤ n + K)).card : ℝ) ≤ 2 * (K : ℝ) + 1 := by
    intro n
    have hsub :
        I.filter (fun m => n ≤ m + K ∧ m ≤ n + K) ⊆ Finset.Ico (n - K) (n + K + 1) := by
      intro m hm
      have hcond := (Finset.mem_filter.mp hm).2
      refine Finset.mem_Ico.mpr ?_
      omega
    have hle :
        (I.filter (fun m => n ≤ m + K ∧ m ≤ n + K)).card ≤ 2 * K + 1 := by
      calc (I.filter (fun m => n ≤ m + K ∧ m ≤ n + K)).card
          ≤ (Finset.Ico (n - K) (n + K + 1)).card := Finset.card_le_card hsub
        _ = n + K + 1 - (n - K) := Nat.card_Ico _ _
        _ ≤ 2 * K + 1 := by omega
    exact_mod_cast hle
  have hband_sum :
      ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (p j * q k) ≤
        (4 / 3 : ℝ) * (2 * (K : ℝ) + 1) := by
    have hamgm :
        ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (p j * q k) ≤
          (1 / 2 : ℝ) *
            (∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (p j) ^ 2) +
          (1 / 2 : ℝ) *
            (∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (q k) ^ 2) := by
      have hpt :
          ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (p j * q k) ≤
            ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K),
              ((1 / 2 : ℝ) * (p j) ^ 2 + (1 / 2 : ℝ) * (q k) ^ 2) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        nlinarith [sq_nonneg (p j - q k)]
      calc ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (p j * q k)
          ≤ ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K),
              ((1 / 2 : ℝ) * (p j) ^ 2 + (1 / 2 : ℝ) * (q k) ^ 2) := hpt
        _ = (1 / 2 : ℝ) *
              (∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (p j) ^ 2) +
            (1 / 2 : ℝ) *
              (∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (q k) ^ 2) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hp_sum :
        ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (p j) ^ 2 ≤
          (4 / 3 : ℝ) * (2 * (K : ℝ) + 1) := by
      calc ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (p j) ^ 2
          = ∑ j ∈ I, ((I.filter (fun k => j ≤ k + K ∧ k ≤ j + K)).card : ℝ) * (p j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ I, (2 * (K : ℝ) + 1) * (p j) ^ 2 := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hcard_band j) (sq_nonneg _)
        _ = (2 * (K : ℝ) + 1) * ∑ j ∈ I, (1 / 4 : ℝ) ^ j * ((S j).card : ℝ) := by
            rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun j _ => hp_sq j
        _ ≤ (2 * (K : ℝ) + 1) * (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hS_l2 (by positivity)
        _ = (4 / 3 : ℝ) * (2 * (K : ℝ) + 1) := by ring
    have hq_sum :
        ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (q k) ^ 2 ≤
          (4 / 3 : ℝ) * (2 * (K : ℝ) + 1) := by
      have hswap :
          ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (q k) ^ 2 =
            ∑ k ∈ I, ∑ j ∈ I.filter (fun j => k ≤ j + K ∧ j ≤ k + K), (q k) ^ 2 := by
        calc ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (q k) ^ 2
            = ∑ j ∈ I, ∑ k ∈ I, if j ≤ k + K ∧ k ≤ j + K then (q k) ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
          _ = ∑ k ∈ I, ∑ j ∈ I, if j ≤ k + K ∧ k ≤ j + K then (q k) ^ 2 else 0 :=
              Finset.sum_comm
          _ = ∑ k ∈ I, ∑ j ∈ I.filter (fun j => k ≤ j + K ∧ j ≤ k + K), (q k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun j _ => rfl
              ext j
              simp only [Finset.mem_filter]
              tauto
      rw [hswap]
      calc ∑ k ∈ I, ∑ j ∈ I.filter (fun j => k ≤ j + K ∧ j ≤ k + K), (q k) ^ 2
          = ∑ k ∈ I, ((I.filter (fun j => k ≤ j + K ∧ j ≤ k + K)).card : ℝ) * (q k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ I, (2 * (K : ℝ) + 1) * (q k) ^ 2 := by
            refine Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_right (hcard_band k) (sq_nonneg _)
        _ = (2 * (K : ℝ) + 1) * ∑ k ∈ I, (1 / 4 : ℝ) ^ k * ((T k).card : ℝ) := by
            rw [← Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun k _ => hq_sq k
        _ ≤ (2 * (K : ℝ) + 1) * (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_left hT_l2 (by positivity)
        _ = (4 / 3 : ℝ) * (2 * (K : ℝ) + 1) := by ring
    linarith only [hamgm, hp_sum, hq_sum]
  calc |∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), F j k|
      ≤ ∑ j ∈ I, |∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), F j k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), |F j k| :=
        Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (4 * α * (p j * q k)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm_le j k
    _ = 4 * α * ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), (p j * q k) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ 4 * α * ((4 / 3 : ℝ) * (2 * (K : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hband_sum (by positivity)
    _ = (16 / 3 : ℝ) * (2 * (K : ℝ) + 1) * α := by ring

/-- Far-pairs (`k ≥ j + K + 1`) bound in the Bilu-Linial dyadic expansion using row `ℓ¹`-norms. -/
private lemma bilu_linial_far_bound {V : Type*} [Fintype V]
    (B : V → V → ℝ) {D α : ℝ} (hD : 0 ≤ D) (hα : 0 < α)
    (hrow : ∀ u, ∑ v, |B u v| ≤ D)
    (M K : ℕ) (hK_pow : D * (1 / 2 : ℝ) ^ K ≤ α)
    (S T : ℕ → Finset V)
    (hS_l2 : ∑ j ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ j * ((S j).card : ℝ) ≤ 4 / 3) :
    |∑ j ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico (j + K + 1) (M + 1),
      ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * ∑ x ∈ S j, ∑ y ∈ T k, B x y)| ≤ (4 / 3 : ℝ) * α := by
  let I : Finset ℕ := Finset.range (M + 1)
  let G : ℕ → ℕ → ℝ := fun j k =>
    (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * ∑ x ∈ S j, ∑ y ∈ T k, B x y
  have hD0 : 0 ≤ D := hD
  have hG_row : ∀ j k, |G j k| ≤ (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * (D * ((S j).card : ℝ)) := by
    intro j k
    have hcut : |∑ x ∈ S j, ∑ y ∈ T k, B x y| ≤ D * ((S j).card : ℝ) := by
      calc |∑ x ∈ S j, ∑ y ∈ T k, B x y|
          ≤ ∑ x ∈ S j, |∑ y ∈ T k, B x y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ S j, ∑ y ∈ T k, |B x y| :=
            Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x ∈ S j, ∑ y, |B x y| := by
            refine Finset.sum_le_sum fun x _ => ?_
            exact Finset.sum_le_univ_sum_of_nonneg fun y => abs_nonneg _
        _ ≤ ∑ _x ∈ S j, D := Finset.sum_le_sum fun x _ => hrow x
        _ = D * ((S j).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hG :
        |G j k| = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * |∑ x ∈ S j, ∑ y ∈ T k, B x y| := by
      simp only [G, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ j),
        abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k)]
    rw [hG]
    exact mul_le_mul_of_nonneg_left hcut (by positivity)
  calc |∑ j ∈ I, ∑ k ∈ Finset.Ico (j + K + 1) (M + 1), G j k|
      ≤ ∑ j ∈ I, |∑ k ∈ Finset.Ico (j + K + 1) (M + 1), G j k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ I, ∑ k ∈ Finset.Ico (j + K + 1) (M + 1), |G j k| :=
        Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ I, ∑ k ∈ Finset.Ico (j + K + 1) (M + 1),
          ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * (D * ((S j).card : ℝ))) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hG_row j k
    _ = ∑ j ∈ I,
          ((1 / 2 : ℝ) ^ j * (D * ((S j).card : ℝ))) *
            (∑ k ∈ Finset.Ico (j + K + 1) (M + 1), (1 / 2 : ℝ) ^ k) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ j ∈ I,
          ((1 / 2 : ℝ) ^ j * (D * ((S j).card : ℝ))) *
            ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ K) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hgeom := sum_Ico_pow_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1) (j + K + 1) (M + 1)
        have hsimp :
            (1 / 2 : ℝ) ^ (j + K + 1) / (1 - 1 / 2 : ℝ) =
              (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ K := by
          rw [pow_succ, pow_add]
          ring
        linarith only [hgeom, hsimp]
    _ = (D * (1 / 2 : ℝ) ^ K) * ∑ j ∈ I, (1 / 4 : ℝ) ^ j * ((S j).card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h4 : (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = (1 / 4 : ℝ) ^ j := by
          rw [← mul_pow]
          norm_num
        calc (1 / 2 : ℝ) ^ j * (D * ((S j).card : ℝ)) * ((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ K)
            = (D * (1 / 2 : ℝ) ^ K) * (((1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j) * ((S j).card : ℝ)) := by
              ring
          _ = (D * (1 / 2 : ℝ) ^ K) * ((1 / 4 : ℝ) ^ j * ((S j).card : ℝ)) := by rw [h4]
    _ ≤ α * (4 / 3 : ℝ) :=
        mul_le_mul hK_pow hS_l2 (Finset.sum_nonneg fun j _ => by positivity) (le_of_lt hα)
    _ = (4 / 3 : ℝ) * α := by ring

/-- Core Bilu-Linial bound for nonnegative unit vectors `u, v`. -/
private lemma bilu_linial_nonneg_unit {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) {D α : ℝ} (hα : 0 < α) (hαD : α ≤ D)
    (hA_symm : ∀ u v, A u v = A v u)
    (hA_diag : ∀ u, A u u = 0)
    (hrow : ∀ u, ∑ v, |A u v| ≤ D)
    (hdisc : ∀ S T : Finset V, Disjoint S T →
      |∑ u ∈ S, ∑ v ∈ T, A u v| ≤ α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)))
    (u v : V → ℝ)
    (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ y, 0 ≤ v y)
    (hu_norm : ∑ x, (u x) ^ 2 = 1) (hv_norm : ∑ y, (v y) ^ 2 = 1) :
    |∑ x, ∑ y, u x * A x y * v y| ≤ 26 * α * (1 + Real.log (D / α)) := by
  have hD : 0 < D := lt_of_lt_of_le hα hαD
  have hcol : ∀ y, ∑ x, |A x y| ≤ D := fun y => by
    have : ∑ x, |A x y| = ∑ x, |A y x| := Finset.sum_congr rfl fun x _ => by rw [hA_symm x y]
    rw [this]
    exact hrow y
  have hu1 : ∀ x, u x ≤ 1 := by
    intro x
    have hsq : (u x) ^ 2 ≤ 1 := by
      rw [← hu_norm]
      exact Finset.single_le_sum (fun z _ => sq_nonneg (u z)) (Finset.mem_univ x)
    nlinarith [hu0 x]
  have hv1 : ∀ y, v y ≤ 1 := by
    intro y
    have hsq : (v y) ^ 2 ≤ 1 := by
      rw [← hv_norm]
      exact Finset.single_le_sum (fun z _ => sq_nonneg (v z)) (Finset.mem_univ y)
    nlinarith [hv0 y]
  have hexM : ∃ M : ℕ, (Fintype.card V : ℝ) * ((1 / 2 : ℝ) ^ M) ^ 2 ≤ (α / D) ^ 2 := by
    by_cases hV : Fintype.card V = 0
    · refine ⟨0, ?_⟩
      simp [hV]
      positivity
    · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
      have htarget : 0 < (α / D) ^ 2 / (Fintype.card V : ℝ) := by positivity
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one htarget (by norm_num : (1 / 4 : ℝ) < 1)
      refine ⟨M, ?_⟩
      have hpow : ((1 / 2 : ℝ) ^ M) ^ 2 = (1 / 4 : ℝ) ^ M := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [hpow]
      exact le_of_lt ((lt_div_iff₀' hVpos).mp hM)
  obtain ⟨M, hM⟩ := hexM
  let bu : V → ℕ → Bool := fun x j => (Nat.floor (u x * (2 : ℝ) ^ M)).testBit (M - j)
  let bv : V → ℕ → Bool := fun y k => (Nat.floor (v y * (2 : ℝ) ^ M)).testBit (M - k)
  let ut : V → ℝ :=
    fun x => ∑ j ∈ Finset.range (M + 1), if bu x j = true then (1 / 2 : ℝ) ^ j else 0
  let vt : V → ℝ :=
    fun y => ∑ k ∈ Finset.range (M + 1), if bv y k = true then (1 / 2 : ℝ) ^ k else 0
  let ru : V → ℝ := fun x => u x - ut x
  let rv : V → ℝ := fun y => v y - vt y
  have hu_props : ∀ x,
      0 ≤ ut x ∧ ut x ≤ u x ∧ ru x ≤ (1 / 2 : ℝ) ^ M ∧
        (∑ j ∈ Finset.range (M + 1), if bu x j = true then (1 / 4 : ℝ) ^ j else 0) ≤
          (4 / 3 : ℝ) * (u x) ^ 2 := fun x => by
    have hd := dyadic_expansion_real (hu0 x) (hu1 x) M
    exact ⟨hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  have hv_props : ∀ y,
      0 ≤ vt y ∧ vt y ≤ v y ∧ rv y ≤ (1 / 2 : ℝ) ^ M ∧
        (∑ k ∈ Finset.range (M + 1), if bv y k = true then (1 / 4 : ℝ) ^ k else 0) ≤
          (4 / 3 : ℝ) * (v y) ^ 2 := fun y => by
    have hd := dyadic_expansion_real (hv0 y) (hv1 y) M
    exact ⟨hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  have hru_norm : Real.sqrt (∑ x, (ru x) ^ 2) ≤ α / D := by
    have hsum : ∑ x, (ru x) ^ 2 ≤ (α / D) ^ 2 := by
      calc ∑ x, (ru x) ^ 2
          ≤ ∑ _x : V, ((1 / 2 : ℝ) ^ M) ^ 2 := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h0 : 0 ≤ ru x := sub_nonneg.mpr (hu_props x).2.1
            exact pow_le_pow_left₀ h0 (hu_props x).2.2.1 2
        _ = (Fintype.card V : ℝ) * ((1 / 2 : ℝ) ^ M) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (α / D) ^ 2 := hM
    calc Real.sqrt (∑ x, (ru x) ^ 2)
        ≤ Real.sqrt ((α / D) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = α / D := Real.sqrt_sq (by positivity)
  have hrv_norm : Real.sqrt (∑ y, (rv y) ^ 2) ≤ α / D := by
    have hsum : ∑ y, (rv y) ^ 2 ≤ (α / D) ^ 2 := by
      calc ∑ y, (rv y) ^ 2
          ≤ ∑ _y : V, ((1 / 2 : ℝ) ^ M) ^ 2 := by
            refine Finset.sum_le_sum fun y _ => ?_
            have h0 : 0 ≤ rv y := sub_nonneg.mpr (hv_props y).2.1
            exact pow_le_pow_left₀ h0 (hv_props y).2.2.1 2
        _ = (Fintype.card V : ℝ) * ((1 / 2 : ℝ) ^ M) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (α / D) ^ 2 := hM
    calc Real.sqrt (∑ y, (rv y) ^ 2)
        ≤ Real.sqrt ((α / D) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = α / D := Real.sqrt_sq (by positivity)
  have hut_norm : Real.sqrt (∑ x, (ut x) ^ 2) ≤ 1 := by
    have hsum : ∑ x, (ut x) ^ 2 ≤ 1 := by
      rw [← hu_norm]
      exact Finset.sum_le_sum fun x _ =>
        pow_le_pow_left₀ (hu_props x).1 (hu_props x).2.1 2
    calc Real.sqrt (∑ x, (ut x) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsum
      _ = 1 := Real.sqrt_one
  have hrem_bound :
      |(∑ x, ∑ y, u x * A x y * v y) - (∑ x, ∑ y, ut x * A x y * vt y)| ≤ 2 * α := by
    have hdiff :
        (∑ x, ∑ y, u x * A x y * v y) - (∑ x, ∑ y, ut x * A x y * vt y) =
          (∑ x, ∑ y, ru x * A x y * v y) + (∑ x, ∑ y, ut x * A x y * rv y) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => by simp only [ru, rv]; ring
    have hb1 : |∑ x, ∑ y, ru x * A x y * v y| ≤ α := by
      have hs := schur_test_bilinear A (le_of_lt hD) (le_of_lt hD) hrow hcol ru v
      rw [hv_norm, Real.sqrt_one, mul_one, Real.sqrt_mul_self (le_of_lt hD)] at hs
      calc |∑ x, ∑ y, ru x * A x y * v y|
          ≤ D * Real.sqrt (∑ x, (ru x) ^ 2) := hs
        _ ≤ D * (α / D) := mul_le_mul_of_nonneg_left hru_norm (le_of_lt hD)
        _ = α := mul_div_cancel₀ α (ne_of_gt hD)
    have hb2 : |∑ x, ∑ y, ut x * A x y * rv y| ≤ α := by
      have hs := schur_test_bilinear A (le_of_lt hD) (le_of_lt hD) hrow hcol ut rv
      rw [Real.sqrt_mul_self (le_of_lt hD)] at hs
      have hprod :
          Real.sqrt (∑ x, (ut x) ^ 2) * Real.sqrt (∑ y, (rv y) ^ 2) ≤ 1 * (α / D) :=
        mul_le_mul hut_norm hrv_norm (Real.sqrt_nonneg _) zero_le_one
      calc |∑ x, ∑ y, ut x * A x y * rv y|
          ≤ D * Real.sqrt (∑ x, (ut x) ^ 2) * Real.sqrt (∑ y, (rv y) ^ 2) := hs
        _ = D * (Real.sqrt (∑ x, (ut x) ^ 2) * Real.sqrt (∑ y, (rv y) ^ 2)) := by ring
        _ ≤ D * (1 * (α / D)) := mul_le_mul_of_nonneg_left hprod (le_of_lt hD)
        _ = α := by rw [one_mul, mul_div_cancel₀ α (ne_of_gt hD)]
    rw [hdiff]
    linarith only [hb1, hb2,
      abs_add_le (∑ x, ∑ y, ru x * A x y * v y) (∑ x, ∑ y, ut x * A x y * rv y)]
  let I : Finset ℕ := Finset.range (M + 1)
  let S : ℕ → Finset V := fun j => Finset.univ.filter fun x => bu x j = true
  let T : ℕ → Finset V := fun k => Finset.univ.filter fun y => bv y k = true
  have hS_l2 : ∑ j ∈ I, (1 / 4 : ℝ) ^ j * ((S j).card : ℝ) ≤ 4 / 3 := by
    calc ∑ j ∈ I, (1 / 4 : ℝ) ^ j * ((S j).card : ℝ)
        = ∑ j ∈ I, ∑ x, if bu x j = true then (1 / 4 : ℝ) ^ j else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ x, ∑ j ∈ I, if bu x j = true then (1 / 4 : ℝ) ^ j else 0 := Finset.sum_comm
      _ ≤ ∑ x, (4 / 3 : ℝ) * (u x) ^ 2 := Finset.sum_le_sum fun x _ => (hu_props x).2.2.2
      _ = 4 / 3 := by rw [← Finset.mul_sum, hu_norm, mul_one]
  have hT_l2 : ∑ k ∈ I, (1 / 4 : ℝ) ^ k * ((T k).card : ℝ) ≤ 4 / 3 := by
    calc ∑ k ∈ I, (1 / 4 : ℝ) ^ k * ((T k).card : ℝ)
        = ∑ k ∈ I, ∑ y, if bv y k = true then (1 / 4 : ℝ) ^ k else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ y, ∑ k ∈ I, if bv y k = true then (1 / 4 : ℝ) ^ k else 0 := Finset.sum_comm
      _ ≤ ∑ y, (4 / 3 : ℝ) * (v y) ^ 2 := Finset.sum_le_sum fun y _ => (hv_props y).2.2.2
      _ = 4 / 3 := by rw [← Finset.mul_sum, hv_norm, mul_one]
  let F : ℕ → ℕ → ℝ := fun j k =>
    (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * ∑ x ∈ S j, ∑ y ∈ T k, A x y
  have hexpand : ∑ x, ∑ y, ut x * A x y * vt y = ∑ j ∈ I, ∑ k ∈ I, F j k := by
    have hterm : ∀ x y : V,
        ut x * A x y * vt y =
          ∑ j ∈ I, ∑ k ∈ I,
            if bu x j = true ∧ bv y k = true then
              (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * A x y
            else 0 := by
      intro x y
      change (∑ j ∈ I, if bu x j = true then (1 / 2 : ℝ) ^ j else 0) * A x y *
        (∑ k ∈ I, if bv y k = true then (1 / 2 : ℝ) ^ k else 0) = _
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hj : bu x j = true
      · by_cases hk : bv y k = true
        · simp only [hj, hk, and_self, ↓reduceIte]
          ring
        · simp [hj, hk]
      · simp [hj]
    calc ∑ x, ∑ y, ut x * A x y * vt y
        = ∑ x, ∑ y, ∑ j ∈ I, ∑ k ∈ I,
            if bu x j = true ∧ bv y k = true then
              (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * A x y
            else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
      _ = ∑ x, ∑ j ∈ I, ∑ y, ∑ k ∈ I,
            if bu x j = true ∧ bv y k = true then
              (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * A x y
            else 0 := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ j ∈ I, ∑ x, ∑ y, ∑ k ∈ I,
            if bu x j = true ∧ bv y k = true then
              (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * A x y
            else 0 :=
          Finset.sum_comm
      _ = ∑ j ∈ I, ∑ x, ∑ k ∈ I, ∑ y,
            if bu x j = true ∧ bv y k = true then
              (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * A x y
            else 0 := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ j ∈ I, ∑ k ∈ I, ∑ x, ∑ y,
            if bu x j = true ∧ bv y k = true then
              (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * A x y
            else 0 := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j ∈ I, ∑ k ∈ I, F j k := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          simp only [F, Finset.mul_sum]
          have hstep1 :
              (∑ x, ∑ y,
                if bu x j = true ∧ bv y k = true then
                  (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * A x y
                else 0) =
              ∑ x, if bu x j = true then
                ∑ y, if bv y k = true then (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) ^ k * A x y else 0
              else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hj : bu x j = true <;> simp [hj]
          rw [hstep1, ← Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_filter]
  let K : ℕ := Nat.ceil (Real.log (D / α) / Real.log 2)
  have hlog_nonneg : 0 ≤ Real.log (D / α) := Real.log_nonneg ((one_le_div hα).mpr hαD)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlt := Real.log_lt_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at hlt
  have hK_pow : D * (1 / 2 : ℝ) ^ K ≤ α := by
    have hceil : Real.log (D / α) / Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
    have hmul : Real.log (D / α) ≤ (K : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hceil
    have hlog_pow : Real.log (D / α) ≤ Real.log ((2 : ℝ) ^ K) := by
      rw [Real.log_pow]
      exact hmul
    have hdiv_le : D / α ≤ (2 : ℝ) ^ K := by
      have hexp := Real.exp_le_exp.mpr hlog_pow
      rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
    have h1 := (div_le_iff₀ hα).mp hdiv_le
    linarith only [h1]
  have hK_upper : (K : ℝ) ≤ 2 * Real.log (D / α) + 1 := by
    have hlt : (K : ℝ) < Real.log (D / α) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlog_nonneg (le_of_lt hlog2_pos))
    have hdiv_le : Real.log (D / α) / Real.log 2 ≤ 2 * Real.log (D / α) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith only [hlog_nonneg, hlog2_half]
    linarith only [hlt, hdiv_le]
  have hclose := bilu_linial_close_bound A hα hA_diag hdisc M K S T hS_l2 hT_l2
  have hfar_r := bilu_linial_far_bound A (le_of_lt hD) hα hrow M K hK_pow S T hS_l2
  have hfar_l :
      |∑ k ∈ I, ∑ j ∈ Finset.Ico (k + K + 1) (M + 1), F j k| ≤ (4 / 3 : ℝ) * α := by
    have hrew :
        ∑ k ∈ I, ∑ j ∈ Finset.Ico (k + K + 1) (M + 1), F j k =
          ∑ k ∈ I, ∑ j ∈ Finset.Ico (k + K + 1) (M + 1),
            ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ j * ∑ y ∈ T k, ∑ x ∈ S j, A y x) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [F]
      have hcomm : ∑ x ∈ S j, ∑ y ∈ T k, A x y = ∑ y ∈ T k, ∑ x ∈ S j, A y x := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => hA_symm x y
      rw [hcomm]
      ring
    rw [hrew]
    exact bilu_linial_far_bound A (le_of_lt hD) hα hrow M K hK_pow T S hT_l2
  have hsplit := bilu_linial_split_sum F M K
  have hut_vt_bound :
      |∑ x, ∑ y, ut x * A x y * vt y| ≤
        (16 / 3 : ℝ) * (2 * (K : ℝ) + 1) * α + (8 / 3 : ℝ) * α := by
    rw [hexpand, hsplit]
    set S1 := ∑ j ∈ I, ∑ k ∈ I.filter (fun k => j ≤ k + K ∧ k ≤ j + K), F j k
    set S2 := ∑ j ∈ I, ∑ k ∈ Finset.Ico (j + K + 1) (M + 1), F j k
    set S3 := ∑ k ∈ I, ∑ j ∈ Finset.Ico (k + K + 1) (M + 1), F j k
    have htri : |S1 + S2 + S3| ≤ |S1| + |S2| + |S3| := by
      linarith only [abs_add_le (S1 + S2) S3, abs_add_le S1 S2]
    linarith only [htri, hclose, hfar_r, hfar_l]
  have htotal :
      |∑ x, ∑ y, u x * A x y * v y| ≤
        |∑ x, ∑ y, ut x * A x y * vt y| +
          |(∑ x, ∑ y, u x * A x y * v y) - (∑ x, ∑ y, ut x * A x y * vt y)| := by
    have hrewrite :
        ∑ x, ∑ y, u x * A x y * v y =
          (∑ x, ∑ y, ut x * A x y * vt y) +
            ((∑ x, ∑ y, u x * A x y * v y) - (∑ x, ∑ y, ut x * A x y * vt y)) := by ring
    conv_lhs => rw [hrewrite]
    exact abs_add_le _ _
  have h2K1 : 2 * (K : ℝ) + 1 ≤ 4 * (1 + Real.log (D / α)) := by
    linarith only [hK_upper, hlog_nonneg]
  have hclose_final :
      (16 / 3 : ℝ) * (2 * (K : ℝ) + 1) * α ≤
        (64 / 3 : ℝ) * α * (1 + Real.log (D / α)) := by
    nlinarith only [h2K1, hα]
  have halpha_le : α ≤ α * (1 + Real.log (D / α)) := by
    nlinarith only [hα, hlog_nonneg]
  linarith only [htotal, hut_vt_bound, hrem_bound, hclose_final, halpha_le]

/-- Nonnegative (unnormalized) version of the Bilu-Linial converse expander mixing lemma. -/
private lemma bilu_linial_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) {D α : ℝ} (hα : 0 < α) (hαD : α ≤ D)
    (hA_symm : ∀ u v, A u v = A v u)
    (hA_diag : ∀ u, A u u = 0)
    (hrow : ∀ u, ∑ v, |A u v| ≤ D)
    (hdisc : ∀ S T : Finset V, Disjoint S T →
      |∑ u ∈ S, ∑ v ∈ T, A u v| ≤ α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)))
    (u v : V → ℝ) (hu0 : ∀ x, 0 ≤ u x) (hv0 : ∀ y, 0 ≤ v y) :
    |∑ x, ∑ y, u x * A x y * v y| ≤
      26 * α * (1 + Real.log (D / α)) *
        Real.sqrt (∑ x, (u x) ^ 2) * Real.sqrt (∑ y, (v y) ^ 2) := by
  have hlog : 0 ≤ Real.log (D / α) := Real.log_nonneg ((one_le_div hα).mpr hαD)
  have hu_sq0 : 0 ≤ ∑ x, (u x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hv_sq0 : 0 ≤ ∑ y, (v y) ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  rcases eq_or_lt_of_le hu_sq0 with hu_zero | hu_pos
  · have hu_eq0 : ∀ x, u x = 0 := fun x => by
      have hle : (u x) ^ 2 ≤ 0 := by
        rw [hu_zero]
        exact Finset.single_le_sum (fun z _ => sq_nonneg (u z)) (Finset.mem_univ x)
      nlinarith [sq_nonneg (u x)]
    have hsum0 : ∑ x, ∑ y, u x * A x y * v y = 0 := by
      simp [hu_eq0]
    rw [hsum0, abs_zero]
    positivity
  · rcases eq_or_lt_of_le hv_sq0 with hv_zero | hv_pos
    · have hv_eq0 : ∀ y, v y = 0 := fun y => by
        have hle : (v y) ^ 2 ≤ 0 := by
          rw [hv_zero]
          exact Finset.single_le_sum (fun z _ => sq_nonneg (v z)) (Finset.mem_univ y)
        nlinarith [sq_nonneg (v y)]
      have hsum0 : ∑ x, ∑ y, u x * A x y * v y = 0 := by
        simp [hv_eq0]
      rw [hsum0, abs_zero]
      positivity
    · set nu : ℝ := Real.sqrt (∑ x, (u x) ^ 2)
      set nv : ℝ := Real.sqrt (∑ y, (v y) ^ 2)
      have hnu : 0 < nu := Real.sqrt_pos.mpr hu_pos
      have hnv : 0 < nv := Real.sqrt_pos.mpr hv_pos
      let u' : V → ℝ := fun x => u x / nu
      let v' : V → ℝ := fun y => v y / nv
      have hu'_norm : ∑ x, (u' x) ^ 2 = 1 := by
        have hsum : ∑ x, (u' x) ^ 2 = (∑ x, (u x) ^ 2) / nu ^ 2 := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun x _ => div_pow (u x) nu 2
        rw [hsum, Real.sq_sqrt (le_of_lt hu_pos), div_self (ne_of_gt hu_pos)]
      have hv'_norm : ∑ y, (v' y) ^ 2 = 1 := by
        have hsum : ∑ y, (v' y) ^ 2 = (∑ y, (v y) ^ 2) / nv ^ 2 := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun y _ => div_pow (v y) nv 2
        rw [hsum, Real.sq_sqrt (le_of_lt hv_pos), div_self (ne_of_gt hv_pos)]
      have hunit :=
        bilu_linial_nonneg_unit A hα hαD hA_symm hA_diag hrow hdisc u' v'
          (fun x => div_nonneg (hu0 x) (le_of_lt hnu))
          (fun y => div_nonneg (hv0 y) (le_of_lt hnv))
          hu'_norm hv'_norm
      have hscale :
          ∑ x, ∑ y, u x * A x y * v y = nu * nv * ∑ x, ∑ y, u' x * A x y * v' y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [u', v']
        field_simp [ne_of_gt hnu, ne_of_gt hnv]
      rw [hscale, abs_mul, abs_of_pos (mul_pos hnu hnv)]
      have hmul := mul_le_mul_of_nonneg_left hunit (le_of_lt (mul_pos hnu hnv))
      linarith

/-- Bilu-Linial converse expander mixing lemma (External E7 / Section 5 Lemma 5.4):
if `A` is a symmetric zero-diagonal matrix with row `ℓ¹`-norms at most `D` and cut discrepancy at
most `α √(|S| |T|)` across all disjoint vertex subsets `S, T`, then its spectral norm is at most
`64 α (1 + log (D / α))`. -/
theorem bilu_linial_converse {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → ℝ) {D α : ℝ} (hα : 0 < α) (hαD : α ≤ D)
    (hA_symm : ∀ u v, A u v = A v u)
    (hA_diag : ∀ u, A u u = 0)
    (hrow : ∀ u, ∑ v, |A u v| ≤ D)
    (hdisc : ∀ S T : Finset V, Disjoint S T →
      |∑ u ∈ S, ∑ v ∈ T, A u v| ≤ α * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)))
    (u v : V → ℝ) :
    |∑ x, ∑ y, u x * A x y * v y| ≤
      64 * α * (1 + Real.log (D / α)) *
        Real.sqrt (∑ x, (u x) ^ 2) * Real.sqrt (∑ y, (v y) ^ 2) := by
  let up : V → ℝ := fun x => max (u x) 0
  let um : V → ℝ := fun x => max (-u x) 0
  let vp : V → ℝ := fun y => max (v y) 0
  let vm : V → ℝ := fun y => max (-v y) 0
  have hup0 : ∀ x, 0 ≤ up x := fun x => le_max_right _ _
  have hum0 : ∀ x, 0 ≤ um x := fun x => le_max_right _ _
  have hvp0 : ∀ y, 0 ≤ vp y := fun y => le_max_right _ _
  have hvm0 : ∀ y, 0 ≤ vm y := fun y => le_max_right _ _
  have hu_eq : ∀ x, u x = up x - um x := fun x => by
    rcases le_total (u x) 0 with h | h
    · simp only [up, um, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · simp only [up, um, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  have hv_eq : ∀ y, v y = vp y - vm y := fun y => by
    rcases le_total (v y) 0 with h | h
    · simp only [vp, vm, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · simp only [vp, vm, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  have hu_sq_split : ∑ x, (up x) ^ 2 + ∑ x, (um x) ^ 2 = ∑ x, (u x) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases le_total (u x) 0 with h | h
    · simp only [up, um, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · simp only [up, um, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  have hv_sq_split : ∑ y, (vp y) ^ 2 + ∑ y, (vm y) ^ 2 = ∑ y, (v y) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rcases le_total (v y) 0 with h | h
    · simp only [vp, vm, max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
      ring
    · simp only [vp, vm, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
      ring
  have hdecomp :
      ∑ x, ∑ y, u x * A x y * v y =
        (∑ x, ∑ y, up x * A x y * vp y) -
        (∑ x, ∑ y, up x * A x y * vm y) -
        (∑ x, ∑ y, um x * A x y * vp y) +
        (∑ x, ∑ y, um x * A x y * vm y) := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hu_eq x, hv_eq y]
    ring
  have hpp := bilu_linial_nonneg A hα hαD hA_symm hA_diag hrow hdisc up vp hup0 hvp0
  have hpm := bilu_linial_nonneg A hα hαD hA_symm hA_diag hrow hdisc up vm hup0 hvm0
  have hmp := bilu_linial_nonneg A hα hαD hA_symm hA_diag hrow hdisc um vp hum0 hvp0
  have hmm := bilu_linial_nonneg A hα hαD hA_symm hA_diag hrow hdisc um vm hum0 hvm0
  set C0 : ℝ := 26 * α * (1 + Real.log (D / α))
  have hlog : 0 ≤ Real.log (D / α) := Real.log_nonneg ((one_le_div hα).mpr hαD)
  have hC0 : 0 ≤ C0 := by positivity
  have htri :
      |∑ x, ∑ y, u x * A x y * v y| ≤
        |∑ x, ∑ y, up x * A x y * vp y| +
        |∑ x, ∑ y, up x * A x y * vm y| +
        |∑ x, ∑ y, um x * A x y * vp y| +
        |∑ x, ∑ y, um x * A x y * vm y| := by
    rw [hdecomp]
    set a := ∑ x, ∑ y, up x * A x y * vp y
    set b := ∑ x, ∑ y, up x * A x y * vm y
    set c := ∑ x, ∑ y, um x * A x y * vp y
    set d := ∑ x, ∑ y, um x * A x y * vm y
    have h1 : |a - b - c + d| ≤ |a - b - c| + |d| := abs_add_le _ _
    have h2 : |a - b - c| ≤ |a - b| + |c| := abs_sub _ _
    have h3 : |a - b| ≤ |a| + |b| := abs_sub _ _
    linarith
  have hsum_u :
      (Real.sqrt (∑ x, (up x) ^ 2) + Real.sqrt (∑ x, (um x) ^ 2)) ^ 2 ≤
        2 * ∑ x, (u x) ^ 2 := by
    have h1 : 0 ≤ ∑ x, (up x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have h2 : 0 ≤ ∑ x, (um x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hexp :
        (Real.sqrt (∑ x, (up x) ^ 2) + Real.sqrt (∑ x, (um x) ^ 2)) ^ 2 =
          (∑ x, (up x) ^ 2) + (∑ x, (um x) ^ 2) +
            2 * Real.sqrt (∑ x, (up x) ^ 2) * Real.sqrt (∑ x, (um x) ^ 2) := by
      have := Real.sq_sqrt h1
      have := Real.sq_sqrt h2
      nlinarith
    have hcs :
        2 * Real.sqrt (∑ x, (up x) ^ 2) * Real.sqrt (∑ x, (um x) ^ 2) ≤
          (∑ x, (up x) ^ 2) + (∑ x, (um x) ^ 2) := by
      nlinarith [sq_nonneg (Real.sqrt (∑ x, (up x) ^ 2) - Real.sqrt (∑ x, (um x) ^ 2)),
        Real.sq_sqrt h1, Real.sq_sqrt h2]
    linarith
  have hsum_v :
      (Real.sqrt (∑ y, (vp y) ^ 2) + Real.sqrt (∑ y, (vm y) ^ 2)) ^ 2 ≤
        2 * ∑ y, (v y) ^ 2 := by
    have h1 : 0 ≤ ∑ y, (vp y) ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
    have h2 : 0 ≤ ∑ y, (vm y) ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
    have hexp :
        (Real.sqrt (∑ y, (vp y) ^ 2) + Real.sqrt (∑ y, (vm y) ^ 2)) ^ 2 =
          (∑ y, (vp y) ^ 2) + (∑ y, (vm y) ^ 2) +
            2 * Real.sqrt (∑ y, (vp y) ^ 2) * Real.sqrt (∑ y, (vm y) ^ 2) := by
      have := Real.sq_sqrt h1
      have := Real.sq_sqrt h2
      nlinarith
    have hcs :
        2 * Real.sqrt (∑ y, (vp y) ^ 2) * Real.sqrt (∑ y, (vm y) ^ 2) ≤
          (∑ y, (vp y) ^ 2) + (∑ y, (vm y) ^ 2) := by
      nlinarith [sq_nonneg (Real.sqrt (∑ y, (vp y) ^ 2) - Real.sqrt (∑ y, (vm y) ^ 2)),
        Real.sq_sqrt h1, Real.sq_sqrt h2]
    linarith
  have hprod_uv :
      (Real.sqrt (∑ x, (up x) ^ 2) + Real.sqrt (∑ x, (um x) ^ 2)) *
        (Real.sqrt (∑ y, (vp y) ^ 2) + Real.sqrt (∑ y, (vm y) ^ 2)) ≤
        2 * Real.sqrt (∑ x, (u x) ^ 2) * Real.sqrt (∑ y, (v y) ^ 2) := by
    have hu_sq0 : 0 ≤ ∑ x, (u x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hv_sq0 : 0 ≤ ∑ y, (v y) ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
    have hsq_le :
        ((Real.sqrt (∑ x, (up x) ^ 2) + Real.sqrt (∑ x, (um x) ^ 2)) *
          (Real.sqrt (∑ y, (vp y) ^ 2) + Real.sqrt (∑ y, (vm y) ^ 2))) ^ 2 ≤
          (2 * Real.sqrt (∑ x, (u x) ^ 2) * Real.sqrt (∑ y, (v y) ^ 2)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hu_sq0, Real.sq_sqrt hv_sq0]
      have hmul := mul_le_mul hsum_u hsum_v (sq_nonneg _) (by positivity)
      linarith
    have hlhs0 :
        0 ≤ (Real.sqrt (∑ x, (up x) ^ 2) + Real.sqrt (∑ x, (um x) ^ 2)) *
          (Real.sqrt (∑ y, (vp y) ^ 2) + Real.sqrt (∑ y, (vm y) ^ 2)) := by positivity
    have hrhs0 : 0 ≤ 2 * Real.sqrt (∑ x, (u x) ^ 2) * Real.sqrt (∑ y, (v y) ^ 2) := by
      positivity
    nlinarith
  have hcomb :
      |∑ x, ∑ y, u x * A x y * v y| ≤
        C0 * ((Real.sqrt (∑ x, (up x) ^ 2) + Real.sqrt (∑ x, (um x) ^ 2)) *
          (Real.sqrt (∑ y, (vp y) ^ 2) + Real.sqrt (∑ y, (vm y) ^ 2))) := by
    have h4 :
        |∑ x, ∑ y, up x * A x y * vp y| +
        |∑ x, ∑ y, up x * A x y * vm y| +
        |∑ x, ∑ y, um x * A x y * vp y| +
        |∑ x, ∑ y, um x * A x y * vm y| ≤
          C0 * Real.sqrt (∑ x, (up x) ^ 2) * Real.sqrt (∑ y, (vp y) ^ 2) +
          C0 * Real.sqrt (∑ x, (up x) ^ 2) * Real.sqrt (∑ y, (vm y) ^ 2) +
          C0 * Real.sqrt (∑ x, (um x) ^ 2) * Real.sqrt (∑ y, (vp y) ^ 2) +
          C0 * Real.sqrt (∑ x, (um x) ^ 2) * Real.sqrt (∑ y, (vm y) ^ 2) := by
      linarith
    linarith
  have h52 :
      |∑ x, ∑ y, u x * A x y * v y| ≤
        52 * α * (1 + Real.log (D / α)) *
          Real.sqrt (∑ x, (u x) ^ 2) * Real.sqrt (∑ y, (v y) ^ 2) := by
    have hstep := mul_le_mul_of_nonneg_left hprod_uv hC0
    have hle : |∑ x, ∑ y, u x * A x y * v y| ≤
        C0 * (2 * Real.sqrt (∑ x, (u x) ^ 2) * Real.sqrt (∑ y, (v y) ^ 2)) :=
      le_trans hcomb hstep
    have heq :
        C0 * (2 * Real.sqrt (∑ x, (u x) ^ 2) * Real.sqrt (∑ y, (v y) ^ 2)) =
          52 * α * (1 + Real.log (D / α)) *
            Real.sqrt (∑ x, (u x) ^ 2) * Real.sqrt (∑ y, (v y) ^ 2) := by
      simp only [C0]
      ring
    linarith
  have htail :
      0 ≤ 12 * α * (1 + Real.log (D / α)) *
        Real.sqrt (∑ x, (u x) ^ 2) * Real.sqrt (∑ y, (v y) ^ 2) := by positivity
  linarith

end Conjectures.Erdos.P585
